import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98524__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def insertBit {α : Type} {n : ℕ} (i : Fin (n + 1)) (c : α) (x : Fin n → α) : Fin (n + 1) → α :=
  fun k =>
    if h : k.val < i.val then x ⟨k.val, by have := i.isLt; omega⟩
    else if h2 : k.val = i.val then c
    else x ⟨k.val - 1, by have := k.isLt; omega⟩

theorem insertBit_ne {α : Type} {n : ℕ} (i : Fin (n + 1)) (c d : α) (x : Fin n → α)
    (k : Fin (n + 1)) (hk : k.val ≠ i.val) : insertBit i c x k = insertBit i d x k := by
  unfold insertBit
  split_ifs <;> first | rfl | omega

theorem rgetD_snoc {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  by_cases h1 : k < l.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1, List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : k = l.length
    · subst h2
      simp
    · rw [if_neg h2]
      obtain ⟨j, hj⟩ : ∃ j, k - l.length = j + 1 := ⟨k - l.length - 1, by omega⟩
      rw [hj]
      simp

theorem rgetD_pre {α : Type} (l e : List α) (d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ e).getD k d = l.getD k d := List.getD_append _ _ _ _ hk

theorem rgetD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k < n) (d : α) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem rgetD_out {α : Type} (l : List α) (d : α) (k : ℕ) (hk : l.length ≤ k) :
    l.getD k d = d := List.getD_eq_default _ _ hk

def gval (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun j => w.getD j false)

def wl (gs : List Gate) (x : List Bool) : List Bool := gs.foldl (fun w g => w ++ [gval w g]) x

theorem wl_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wl (gs ++ [g]) x = wl gs x ++ [gval (wl gs x) g] := by
  unfold wl
  rw [List.foldl_append]
  rfl

theorem wl_length (gs : List Gate) (x : List Bool) : (wl gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [wl_snoc, List.length_append, ih]
    simp only [List.length_singleton, List.length_append]
    omega

theorem wires_wl (C : Circuit) (x : List Bool) : C.wires x = wl C.gates x := rfl

def okFan (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem fan_iff (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, okFan g := by
  unfold FanInTwo okFan
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

def reads (k : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ g.inputs.head? = some k) ∨ (g.op ≠ GateOp.not ∧ k ∈ g.inputs)

def rdV (w : List Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr k => w.getD k false

def rights : List (Bool ⊕ ℕ) → List ℕ
  | [] => []
  | Sum.inl _ :: vs => rights vs
  | Sum.inr a :: vs => a :: rights vs

theorem rights_length (vs : List (Bool ⊕ ℕ)) : (rights vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [rights]
  | cons v vs ih =>
    cases v with
    | inl b => simp [rights]; omega
    | inr a => simp [rights]; omega

theorem rights_lt (vs : List (Bool ⊕ ℕ)) (b : Bool) (h : Sum.inl b ∈ vs) :
    (rights vs).length < vs.length := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    have := rights_length vs
    rcases List.mem_cons.1 h with h' | h'
    · subst h'
      simp [rights]
      omega
    · cases v with
      | inl b => simp [rights]; omega
      | inr a => simp [rights]; have := ih h'; omega

theorem mem_rights (vs : List (Bool ⊕ ℕ)) (a : ℕ) (h : a ∈ rights vs) : Sum.inr a ∈ vs := by
  induction vs with
  | nil => simp [rights] at h
  | cons v vs ih =>
    cases v with
    | inl b => simp only [rights] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr c =>
      simp only [rights, List.mem_cons] at h
      rcases h with h | h
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem all_rights (w : List Bool) (vs : List (Bool ⊕ ℕ)) (h : Sum.inl false ∉ vs) :
    (vs.map (rdV w)).all id = ((rights vs).map fun j => w.getD j false).all id := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h' : Sum.inl false ∉ vs := fun hm => h (List.mem_cons_of_mem _ hm)
    cases v with
    | inl b =>
      cases b
      · exact absurd List.mem_cons_self h
      · simp [rights, rdV, ih h']
    | inr a => simp [rights, rdV, ih h']

theorem any_rights (w : List Bool) (vs : List (Bool ⊕ ℕ)) (h : Sum.inl true ∉ vs) :
    (vs.map (rdV w)).any id = ((rights vs).map fun j => w.getD j false).any id := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h' : Sum.inl true ∉ vs := fun hm => h (List.mem_cons_of_mem _ hm)
    cases v with
    | inl b =>
      cases b
      · simp [rights, rdV, ih h']
      · exact absurd List.mem_cons_self h
    | inr a => simp [rights, rdV, ih h']

def collapse (d : Bool) (op : GateOp) : List ℕ → (Bool ⊕ ℕ) ⊕ Gate
  | [] => Sum.inl (Sum.inl d)
  | [a] => Sum.inl (Sum.inr a)
  | a :: b :: r => Sum.inr ⟨op, a :: b :: r⟩

def redAnd (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  if Sum.inl false ∈ vs then Sum.inl (Sum.inl false) else collapse true GateOp.and (rights vs)

def redOr (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  if Sum.inl true ∈ vs then Sum.inl (Sum.inl true) else collapse false GateOp.or (rights vs)

def redNot : List (Bool ⊕ ℕ) → (Bool ⊕ ℕ) ⊕ Gate
  | [] => Sum.inl (Sum.inl true)
  | Sum.inl b :: _ => Sum.inl (Sum.inl (!b))
  | Sum.inr a :: _ => Sum.inr ⟨GateOp.not, [a]⟩

def redG (op : GateOp) (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  match op with
  | GateOp.and => redAnd vs
  | GateOp.or => redOr vs
  | GateOp.not => redNot vs
  | op => Sum.inr ⟨op, rights vs⟩

def outVal (w : List Bool) : (Bool ⊕ ℕ) ⊕ Gate → Bool
  | Sum.inl v => rdV w v
  | Sum.inr h => gval w h

theorem collapse_and (w : List Bool) (ws : List ℕ) :
    outVal w (collapse true GateOp.and ws) = (ws.map fun j => w.getD j false).all id := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse, outVal, rdV, gval, GateOp.eval]

theorem collapse_or (w : List Bool) (ws : List ℕ) :
    outVal w (collapse false GateOp.or ws) = (ws.map fun j => w.getD j false).any id := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse, outVal, rdV, gval, GateOp.eval]

theorem collapse_gate (d : Bool) (op : GateOp) (ws : List ℕ) (h : Gate)
    (hr : collapse d op ws = Sum.inr h) : h.op = op ∧ h.inputs = ws := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse] at hr
  subst hr
  exact ⟨rfl, rfl⟩

theorem collapse_copy (d : Bool) (op : GateOp) (ws : List ℕ) (a : ℕ)
    (hr : collapse d op ws = Sum.inl (Sum.inr a)) : a ∈ ws := by
  rcases ws with _ | ⟨c, _ | ⟨b, r⟩⟩ <;> simp [collapse] at hr
  simp [hr]

theorem collapse_short (d : Bool) (op : GateOp) (ws : List ℕ) (hl : ws.length ≤ 1) :
    ∃ v, collapse d op ws = Sum.inl v := by
  rcases ws with _ | ⟨c, _ | ⟨b, r⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · simp at hl

theorem redG_sound (w : List Bool) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (vs : List (Bool ⊕ ℕ)) :
    outVal w (redG op vs) = op.eval (vs.map (rdV w)) := by
  rcases hop with rfl | rfl | rfl
  · simp only [redG, redAnd]
    by_cases h : Sum.inl false ∈ vs
    · rw [if_pos h]
      simp only [outVal, rdV, GateOp.eval]
      symm
      rw [List.all_eq_false]
      exact ⟨false, List.mem_map.2 ⟨_, h, rfl⟩, by simp⟩
    · rw [if_neg h, GateOp.eval, all_rights w vs h, collapse_and]
  · simp only [redG, redOr]
    by_cases h : Sum.inl true ∈ vs
    · rw [if_pos h]
      simp only [outVal, rdV, GateOp.eval]
      symm
      rw [List.any_eq_true]
      exact ⟨true, List.mem_map.2 ⟨_, h, rfl⟩, by simp⟩
    · rw [if_neg h, GateOp.eval, any_rights w vs h, collapse_or]
  · simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot, outVal, rdV, GateOp.eval]
    · cases v <;> simp [redNot, outVal, rdV, gval, GateOp.eval]

theorem redG_fan (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (vs : List (Bool ⊕ ℕ)) (hl : vs.length ≤ 2) (h : Gate) (hr : redG op vs = Sum.inr h) :
    okFan h := by
  have hrl := rights_length vs
  rcases hop with rfl | rfl | rfl
  · simp only [redG, redAnd] at hr
    split_ifs at hr
    obtain ⟨h1, h2⟩ := collapse_gate _ _ _ _ hr
    exact ⟨Or.inl h1, by rw [h2]; omega⟩
  · simp only [redG, redOr] at hr
    split_ifs at hr
    obtain ⟨h1, h2⟩ := collapse_gate _ _ _ _ hr
    exact ⟨Or.inr (Or.inl h1), by rw [h2]; omega⟩
  · simp only [redG] at hr
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot] at hr
    · cases v <;> simp [redNot] at hr
      subst hr
      exact ⟨Or.inr (Or.inr rfl), by simp⟩

theorem redG_copy (op : GateOp) (vs : List (Bool ⊕ ℕ)) (a : ℕ)
    (hr : redG op vs = Sum.inl (Sum.inr a)) : Sum.inr a ∈ vs := by
  cases op with
  | and =>
    simp only [redG, redAnd] at hr
    split_ifs at hr
    · simp at hr
    · exact mem_rights vs _ (collapse_copy _ _ _ _ hr)
  | or =>
    simp only [redG, redOr] at hr
    split_ifs at hr
    · simp at hr
    · exact mem_rights vs _ (collapse_copy _ _ _ _ hr)
  | not =>
    simp only [redG] at hr
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot] at hr
    · cases v <;> simp [redNot] at hr
  | mod m => simp [redG] at hr
  | maj => simp [redG] at hr

theorem redG_elim (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (vs : List (Bool ⊕ ℕ)) (hl : vs.length ≤ 2) (b : Bool)
    (hb : (op = GateOp.not ∧ vs.head? = some (Sum.inl b)) ∨ (op ≠ GateOp.not ∧ Sum.inl b ∈ vs)) :
    ∃ v, redG op vs = Sum.inl v := by
  rcases hop with rfl | rfl | rfl
  · have hm : Sum.inl b ∈ vs := by simpa using hb
    have hlt := rights_lt vs b hm
    simp only [redG, redAnd]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact collapse_short _ _ _ (by omega)
  · have hm : Sum.inl b ∈ vs := by simpa using hb
    have hlt := rights_lt vs b hm
    simp only [redG, redOr]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact collapse_short _ _ _ (by omega)
  · have hh : vs.head? = some (Sum.inl b) := by simpa using hb
    simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp at hh
    · simp at hh
      subst hh
      exact ⟨_, rfl⟩

def ctrl (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem redG_ctrl (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (vs : List (Bool ⊕ ℕ))
    (hb : (g.op = GateOp.not ∧ vs.head? = some (Sum.inl (ctrl g))) ∨
      (g.op ≠ GateOp.not ∧ Sum.inl (ctrl g) ∈ vs)) :
    ∃ b, redG g.op vs = Sum.inl (Sum.inl b) := by
  unfold ctrl at hb
  rcases hop with h | h | h <;> rw [h] at hb ⊢
  · have hm : Sum.inl false ∈ vs := by simpa using hb
    simp only [redG, redAnd]
    rw [if_pos hm]
    exact ⟨_, rfl⟩
  · have hm : Sum.inl true ∈ vs := by simpa using hb
    simp only [redG, redOr]
    rw [if_pos hm]
    exact ⟨_, rfl⟩
  · have hh : vs.head? = some (Sum.inl false) := by simpa using hb
    simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp at hh
    · simp at hh
      subst hh
      exact ⟨_, rfl⟩

def vsOf (m : List (Bool ⊕ ℕ)) (g : Gate) : List (Bool ⊕ ℕ) :=
  g.inputs.map fun j => m.getD j (Sum.inl false)

theorem reads_sees (g : Gate) (m : List (Bool ⊕ ℕ)) (k : ℕ) (b : Bool)
    (hk : m.getD k (Sum.inl false) = Sum.inl b) (hr : reads k g) :
    (g.op = GateOp.not ∧ (vsOf m g).head? = some (Sum.inl b)) ∨
      (g.op ≠ GateOp.not ∧ Sum.inl b ∈ vsOf m g) := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_⟩
    rw [vsOf, List.head?_map, h2]
    exact congrArg some hk
  · right
    exact ⟨h1, List.mem_map.2 ⟨k, h2, hk⟩⟩

def sstep (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) : List Gate × List (Bool ⊕ ℕ) :=
  match redG g.op (vsOf acc.2 g) with
  | Sum.inl v => (acc.1, acc.2 ++ [v])
  | Sum.inr h => (acc.1 ++ [h], acc.2 ++ [Sum.inr (n + acc.1.length)])

theorem sstep_pre (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    ∃ v, (sstep n acc g).2 = acc.2 ++ [v] := by
  unfold sstep
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem sstep_len1 (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    (sstep n acc g).1.length ≤ acc.1.length + 1 := by
  unfold sstep
  split <;> simp

theorem sstep_elim (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) (v : Bool ⊕ ℕ)
    (hv : redG g.op (vsOf acc.2 g) = Sum.inl v) : sstep n acc g = (acc.1, acc.2 ++ [v]) := by
  unfold sstep
  rw [hv]

theorem fold_pre (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    ∃ e, (gs.foldl (sstep n) acc).2 = acc.2 ++ e ∧ e.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨v, hv⟩ := sstep_pre n acc g
    obtain ⟨e, he, hl⟩ := ih (sstep n acc g)
    refine ⟨v :: e, ?_, by simp [hl]⟩
    rw [List.foldl_cons, he, hv]
    simp

theorem fold_len1 (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    (gs.foldl (sstep n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    have := ih (sstep n acc g)
    have := sstep_len1 n acc g
    simp
    omega

theorem fold_getD (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) (k : ℕ)
    (hk : k < acc.2.length) :
    (gs.foldl (sstep n) acc).2.getD k (Sum.inl false) = acc.2.getD k (Sum.inl false) := by
  obtain ⟨e, he, -⟩ := fold_pre n gs acc
  rw [he]
  exact rgetD_pre _ _ _ _ hk

theorem fold_len2 (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    (gs.foldl (sstep n) acc).2.length = acc.2.length + gs.length := by
  obtain ⟨e, he, hl⟩ := fold_pre n gs acc
  rw [he, List.length_append, hl]

theorem fold_fan (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ))
    (hacc : ∀ h ∈ acc.1, okFan h) (hgs : ∀ g ∈ gs, okFan g) :
    ∀ h ∈ (gs.foldl (sstep n) acc).1, okFan h := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    have hg := hgs g List.mem_cons_self
    unfold sstep
    split
    · exact hacc
    · rename_i h hr
      intro h' hh'
      rcases List.mem_append.1 hh' with hh' | hh'
      · exact hacc h' hh'
      · simp at hh'
        subst hh'
        exact redG_fan g.op hg.1 _ (by simpa [vsOf] using hg.2) _ hr

def m0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn (insertBit i (Sum.inl c) (fun k : Fin n => Sum.inr k.val))

theorem m0_length {n : ℕ} (i : Fin (n + 1)) (c : Bool) : (m0 i c).length = n + 1 := by
  simp [m0]

theorem m0_at {n : ℕ} (i : Fin (n + 1)) (c : Bool) :
    (m0 i c).getD i.val (Sum.inl false) = Sum.inl c := by
  rw [m0, rgetD_ofFn _ _ i.isLt]
  simp [insertBit]

def simR (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) : List Gate × List (Bool ⊕ ℕ) :=
  gs.foldl (sstep n) ([], m0 i c)

theorem simR_snoc (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) (g : Gate) :
    simR n i c (gs ++ [g]) = sstep n (simR n i c gs) g := by
  unfold simR
  rw [List.foldl_append]
  rfl

theorem simR_at (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) :
    (simR n i c gs).2.getD i.val (Sum.inl false) = Sum.inl c := by
  unfold simR
  rw [fold_getD n gs _ _ (by have := i.isLt; simp [m0_length]; omega)]
  exact m0_at i c

theorem simR_inv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (gs : List Gate)
    (hgs : ∀ g ∈ gs, okFan g) :
    (simR n i c gs).2.length = (wl gs (List.ofFn (insertBit i c x))).length ∧
    (∀ k, (wl gs (List.ofFn (insertBit i c x))).getD k false =
      rdV (wl (simR n i c gs).1 (List.ofFn x)) ((simR n i c gs).2.getD k (Sum.inl false))) ∧
    (∀ k a, (simR n i c gs).2.getD k (Sum.inl false) = Sum.inr a →
      a < (wl (simR n i c gs).1 (List.ofFn x)).length) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [simR, m0_length, wl], ?_, ?_⟩
    · intro k
      simp only [simR, List.foldl_nil, wl]
      by_cases hk : k < n + 1
      · rw [rgetD_ofFn _ _ hk, m0, rgetD_ofFn _ _ hk]
        have hi := i.isLt
        unfold insertBit
        dsimp only
        split_ifs with h1 h2
        · simp only [rdV]
          rw [rgetD_ofFn _ _ (by omega)]
        · rfl
        · simp only [rdV]
          rw [rgetD_ofFn _ _ (by omega)]
      · rw [rgetD_out _ _ _ (by simp; omega), m0, rgetD_out _ _ _ (by simp; omega)]
        rfl
    · intro k a h
      simp only [simR, List.foldl_nil, wl] at h ⊢
      rw [List.length_ofFn]
      by_cases hk : k < n + 1
      · rw [m0, rgetD_ofFn _ _ hk] at h
        have hi := i.isLt
        unfold insertBit at h
        dsimp only at h
        split_ifs at h with h1 h2
        · cases h
          omega
        · cases h
          omega
      · rw [m0, rgetD_out _ _ _ (by simp; omega)] at h
        simp at h
  | append_singleton gs g ih =>
    have hg := hgs g (List.mem_append_right _ (List.mem_singleton_self g))
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    rw [simR_snoc, wl_snoc]
    have hval : gval (wl gs (List.ofFn (insertBit i c x))) g =
        g.op.eval ((vsOf (simR n i c gs).2 g).map (rdV (wl (simR n i c gs).1 (List.ofFn x)))) := by
      unfold gval vsOf
      rw [List.map_map]
      congr 1
      exact List.map_congr_left (fun j _ => ih2 j)
    have hsound := redG_sound (wl (simR n i c gs).1 (List.ofFn x)) g.op hg.1
      (vsOf (simR n i c gs).2 g)
    unfold sstep
    split
    · rename_i v hv
      rw [hv] at hsound
      simp only [outVal] at hsound
      refine ⟨by simp [ih1], ?_, ?_⟩
      · intro k
        rw [rgetD_snoc, rgetD_snoc, ← ih1]
        split_ifs with h1 h2
        · exact ih2 k
        · rw [hval, hsound]
        · rfl
      · intro k a h
        rw [rgetD_snoc] at h
        split_ifs at h with h1 h2
        · exact ih3 k a h
        · subst h
          obtain ⟨j, -, hj⟩ := List.mem_map.1 (redG_copy _ _ _ hv)
          exact ih3 j a hj
    · rename_i h hv
      rw [hv] at hsound
      simp only [outVal] at hsound
      have hlen : (wl (simR n i c gs).1 (List.ofFn x)).length = n + (simR n i c gs).1.length := by
        rw [wl_length]; simp
      have hlift : ∀ k, rdV (wl ((simR n i c gs).1 ++ [h]) (List.ofFn x))
          ((simR n i c gs).2.getD k (Sum.inl false)) =
          rdV (wl (simR n i c gs).1 (List.ofFn x)) ((simR n i c gs).2.getD k (Sum.inl false)) := by
        intro k
        rcases hm : (simR n i c gs).2.getD k (Sum.inl false) with b | a
        · rfl
        · simp only [rdV]
          rw [wl_snoc]
          exact rgetD_pre _ _ _ _ (ih3 k a hm)
      refine ⟨by simp [ih1], ?_, ?_⟩
      · intro k
        rw [rgetD_snoc, rgetD_snoc, ← ih1]
        split_ifs with h1 h2
        · rw [ih2 k, hlift k]
        · simp only [rdV]
          rw [wl_snoc, ← hlen, rgetD_snoc]
          simp only [lt_irrefl, if_false, if_true]
          rw [hval, hsound]
        · rfl
      · intro k a hk
        rw [wl_snoc, List.length_append, List.length_singleton]
        rw [rgetD_snoc] at hk
        split_ifs at hk with h1 h2
        · have := ih3 k a hk; omega
        · simp at hk; omega

theorem simR_out {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (C : Circuit) (hok : ∀ g ∈ C.gates, okFan g)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) (x : Fin n → Bool) :
    f (insertBit i c x) = rdV (wl (simR n i c C.gates).1 (List.ofFn x))
      ((simR n i c C.gates).2.getD C.output (Sum.inl false)) := by
  rw [← hev, Circuit.eval, wires_wl]
  exact (simR_inv n i c x C.gates hok).2.1 C.output

theorem simR_bound {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2)) (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t')
    (C : Circuit) (hfan : FanInTwo C)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :
    lb ≤ (simR n i c C.gates).1.length ∧
      ∃ a, (simR n i c C.gates).2.getD C.output (Sum.inl false) = Sum.inr a := by
  have hok := (fan_iff C).1 hfan
  rcases hm : (simR n i c C.gates).2.getD C.output (Sum.inl false) with b | a
  · exfalso
    obtain ⟨x1, x2, hx⟩ := hnc
    apply hx
    rw [simR_out f i c C hok hev x1, simR_out f i c C hok hev x2, hm]
    rfl
  · refine ⟨?_, a, rfl⟩
    apply hsub
    refine ⟨⟨(simR n i c C.gates).1, a⟩, ?_, le_refl _, ?_⟩
    · rw [fan_iff]
      exact fold_fan n C.gates _ (by simp) hok
    · intro x
      show _ = f (insertBit i c x)
      rw [simR_out f i c C hok hev x, hm]
      rfl

theorem agree (S : ℕ → Prop) (X Y : List Bool) (hl : X.length = Y.length)
    (hxy : ∀ k, ¬ S k → X.getD k false = Y.getD k false) (gs : List Gate)
    (hfree : ∀ j (hj : j < gs.length), ¬ S (X.length + j) →
      ∀ k, S k → k < X.length + j → ¬ reads k gs[j]) :
    ∀ k, ¬ S k → (wl gs X).getD k false = (wl gs Y).getD k false := by
  induction gs using List.reverseRecOn with
  | nil => exact hxy
  | append_singleton gs g ih =>
    have ih' := ih (fun j hj hS k hk hlt => by
      have := hfree j (by simp; omega) hS k hk hlt
      rwa [List.getElem_append_left hj] at this)
    have hlast := hfree gs.length (by simp)
    simp only [List.getElem_concat_length] at hlast
    have hlx := wl_length gs X
    have hly := wl_length gs Y
    intro k hk
    rw [wl_snoc, wl_snoc, rgetD_snoc, rgetD_snoc, hlx, hly, ← hl]
    split_ifs with h1 h2
    · rw [← hlx, ← hly] at *
      exact ih' k hk
    · subst h2
      have hS := hlast hk
      have hin : ∀ k', ¬ reads k' g → (¬ S k' ∨ X.length + gs.length ≤ k') →
          (wl gs X).getD k' false = (wl gs Y).getD k' false := by
        intro k' _ hk'
        rcases hk' with hk' | hk'
        · exact ih' k' hk'
        · rw [rgetD_out _ _ _ (by omega), rgetD_out _ _ _ (by omega)]
      have hgood : ∀ k', reads k' g → (wl gs X).getD k' false = (wl gs Y).getD k' false := by
        intro k' hr
        by_cases hs : S k'
        · by_cases hlt : k' < X.length + gs.length
          · exact absurd hr (hS k' hs hlt)
          · rw [rgetD_out _ _ _ (by omega), rgetD_out _ _ _ (by omega)]
        · exact ih' k' hs
      unfold gval
      by_cases hnot : g.op = GateOp.not
      · rw [hnot]
        simp only [GateOp.eval]
        rcases hin2 : g.inputs with _ | ⟨k', r⟩
        · rfl
        · have hr : reads k' g := Or.inl ⟨hnot, by rw [hin2]; rfl⟩
          simp only [List.map_cons, List.headD_cons]
          rw [hgood k' hr]
      · congr 1
        apply List.map_congr_left
        intro k' hk'
        exact hgood k' (Or.inr ⟨hnot, hk'⟩)
    · rfl

theorem nodep {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (C : Circuit) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (S : ℕ → Prop) (hSi : S i.val) (hout : ¬ S C.output)
    (hfree : ∀ j (hj : j < C.gates.length), ¬ S (n + 1 + j) →
      ∀ k, S k → k < n + 1 + j → ¬ reads k C.gates[j]) : False := by
  obtain ⟨x, hx⟩ := hdep
  apply hx
  rw [← hev, ← hev, Circuit.eval, Circuit.eval, wires_wl, wires_wl]
  refine agree S _ _ (by simp) ?_ C.gates (by simpa using hfree) C.output hout
  intro k hk
  by_cases hkn : k < n + 1
  · rw [rgetD_ofFn _ _ hkn, rgetD_ofFn _ _ hkn]
    apply insertBit_ne
    intro h
    apply hk
    simp only at h
    rw [h]
    exact hSi
  · rw [rgetD_out _ _ _ (by simp; omega), rgetD_out _ _ _ (by simp; omega)]

theorem get_mem_left (A B : List Gate) (g : Gate) (j : ℕ) (hj : j < (A ++ g :: B).length)
    (hlt : j < A.length) : (A ++ g :: B)[j] ∈ A := by
  rw [List.getElem_append_left hlt]
  exact List.getElem_mem hlt

theorem get_mem_right (A B : List Gate) (g : Gate) :
    ∀ (j : ℕ) (hj : j < (A ++ g :: B).length), A.length < j → (A ++ g :: B)[j] ∈ B := by
  induction A with
  | nil =>
    intro j hj hgt
    cases j with
    | zero => simp at hgt
    | succ j => simp
  | cons a A ih =>
    intro j hj hgt
    cases j with
    | zero => simp at hgt
    | succ j =>
      simp only [List.cons_append, List.getElem_cons_succ]
      exact ih j _ (by simp at hgt; omega)

theorem first_reads (k : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, reads k g) :
    ∃ A g B, gs = A ++ g :: B ∧ reads k g ∧ ∀ g' ∈ A, ¬ reads k g' := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hg : reads k g
    · exact ⟨[], g, gs, rfl, hg, by simp⟩
    · obtain ⟨g', hg', hr⟩ := h
      rcases List.mem_cons.1 hg' with rfl | hm
      · exact absurd hr hg
      · obtain ⟨A, g2, B, hAB, hr2, hA⟩ := ih ⟨g', hm, hr⟩
        refine ⟨g :: A, g2, B, by rw [hAB]; rfl, hr2, ?_⟩
        intro g3 hg3
        rcases List.mem_cons.1 hg3 with rfl | hm3
        · exact hg
        · exact hA g3 hm3

theorem elim_at (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) (hg : okFan g)
    (k : ℕ) (b : Bool) (hk : acc.2.getD k (Sum.inl false) = Sum.inl b) (hr : reads k g) :
    (sstep n acc g).1 = acc.1 := by
  obtain ⟨v, hv⟩ := redG_elim g.op hg.1 (vsOf acc.2 g) (by simpa [vsOf] using hg.2) b
    (reads_sees g acc.2 k b hk hr)
  rw [sstep_elim n acc g v hv]

theorem reads_exists {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (C : Circuit) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hout : C.output ≠ i.val) : ∃ g ∈ C.gates, reads i.val g := by
  by_contra hno
  refine nodep f i hdep C hev (fun k => k = i.val) rfl hout ?_
  intro j hj _ k hk _ hr
  exact hno ⟨_, List.getElem_mem hj, hk ▸ hr⟩

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hok := (fan_iff C).1 hfan
  obtain ⟨hlb, a, ha⟩ := simR_bound f i c hnc lb hsub C hfan hev
  have hout : C.output ≠ i.val := by
    intro h
    rw [h, simR_at] at ha
    simp at ha
  obtain ⟨g, hg, hr⟩ := reads_exists f i hdep C hev hout
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hg
  have hcnt : (simR n i c C.gates).1.length + 1 ≤ C.gates.length := by
    unfold simR
    rw [hAB, List.foldl_append, List.foldl_cons]
    have h1 := fold_len1 n A ([], m0 i c)
    have h2 := fold_len1 n B (sstep n (A.foldl (sstep n) ([], m0 i c)) g)
    have h3 := elim_at n (A.foldl (sstep n) ([], m0 i c)) g (hok g hg) i.val c
      (by rw [fold_getD n A _ _ (by have := i.isLt; simp [m0_length]; omega)]; exact m0_at i c) hr
    rw [h3] at h2
    simp at h1 h2 ⊢
    omega
  unfold Circuit.size at hsz
  omega

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hok := (fan_iff C).1 hfan
  unfold Circuit.size at hsz
  have hout0 : C.output ≠ i.val := by
    intro h
    obtain ⟨-, a, ha⟩ := simR_bound f i false hnc0 lb hsub0 C hfan hev
    rw [h, simR_at] at ha
    simp at ha
  obtain ⟨A, g1, B, hAB, hr1, hA⟩ := first_reads i.val C.gates (reads_exists f i hdep C hev hout0)
  have hg1 : okFan g1 := hok g1 (by rw [hAB]; simp)
  have hmA : ∀ c, (A.foldl (sstep n) ([], m0 i c)).2.getD i.val (Sum.inl false) = Sum.inl c := by
    intro c
    rw [fold_getD n A _ _ (by have := i.isLt; simp [m0_length]; omega)]
    exact m0_at i c
  by_cases hB : ∃ g ∈ B, reads i.val g
  · obtain ⟨hlb, -⟩ := simR_bound f i false hnc0 lb hsub0 C hfan hev
    obtain ⟨g2, hg2, hr2⟩ := hB
    obtain ⟨B1, B2, hB12⟩ := List.append_of_mem hg2
    have hg2' : okFan g2 := hok g2 (by rw [hAB, hB12]; simp)
    have hcnt : (simR n i false C.gates).1.length + 2 ≤ C.gates.length := by
      unfold simR
      rw [hAB, hB12, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
      have e1 := elim_at n (A.foldl (sstep n) ([], m0 i false)) g1 hg1 i.val false (hmA false) hr1
      have h1 := fold_len1 n A ([], m0 i false)
      have h2 := fold_len1 n B1 (sstep n (A.foldl (sstep n) ([], m0 i false)) g1)
      obtain ⟨v1, hv1⟩ := redG_elim g1.op hg1.1 _ (by simpa [vsOf] using hg1.2) false
        (reads_sees g1 _ i.val false (hmA false) hr1)
      have e2 := elim_at n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i false)) g1))
        g2 hg2' i.val false (by
          have hi := i.isLt
          have hlA := fold_len2 n A ([], m0 i false)
          rw [m0_length] at hlA
          rw [fold_getD, sstep_elim n _ g1 v1 hv1]
          · simp only
            rw [rgetD_pre _ _ _ _ (by omega)]
            exact hmA false
          · rw [sstep_elim n _ g1 v1 hv1]
            simp only [List.length_append, List.length_singleton]
            omega) hr2
      have h3 := fold_len1 n B2
        (sstep n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i false)) g1)) g2)
      rw [e2] at h3
      rw [e1] at h2
      simp at h1 h2 h3 ⊢
      omega
    omega
  · have key : ∀ c, (∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2)) →
        (∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') →
        c = ctrl g1 → lb + 2 ≤ t := by
      intro c hnc hsub hc
      obtain ⟨hlb, a, ha⟩ := simR_bound f i c hnc lb hsub C hfan hev
      have hsA := fold_len2 n A ([], m0 i c)
      rw [m0_length] at hsA
      obtain ⟨b, hb⟩ := redG_ctrl g1 hg1.1 (vsOf (A.foldl (sstep n) ([], m0 i c)).2 g1)
        (by rw [← hc]; exact reads_sees g1 _ i.val c (hmA c) hr1)
      have hs1 := sstep_elim n (A.foldl (sstep n) ([], m0 i c)) g1 _ hb
      have hw1 : ∀ D : List Gate,
          (D.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)).2.getD
            (n + 1 + A.length) (Sum.inl false) = Sum.inl b := by
        intro D
        rw [fold_getD, hs1]
        · simp only
          rw [rgetD_snoc, if_neg (by omega), if_pos hsA.symm]
        · rw [hs1]; simp only [List.length_append, List.length_singleton]; omega
      by_cases hB' : ∃ g ∈ B, reads (n + 1 + A.length) g
      · obtain ⟨g2, hg2, hr2⟩ := hB'
        obtain ⟨B1, B2, hB12⟩ := List.append_of_mem hg2
        have hg2' : okFan g2 := hok g2 (by rw [hAB, hB12]; simp)
        have hcnt : (simR n i c C.gates).1.length + 2 ≤ C.gates.length := by
          unfold simR
          rw [hAB, hB12, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
          have h1 := fold_len1 n A ([], m0 i c)
          have h2 := fold_len1 n B1 (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)
          have e2 := elim_at n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1))
            g2 hg2' _ b (hw1 B1) hr2
          have h3 := fold_len1 n B2
            (sstep n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)) g2)
          have e1 : (sstep n (A.foldl (sstep n) ([], m0 i c)) g1).1 =
              (A.foldl (sstep n) ([], m0 i c)).1 := by rw [hs1]
          rw [e2] at h3
          rw [e1] at h2
          simp at h1 h2 h3 ⊢
          omega
        omega
      · exfalso
        have hfin : (simR n i c C.gates).2 =
            (B.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)).2 := by
          unfold simR
          rw [hAB, List.foldl_append, List.foldl_cons]
        have hoi : C.output ≠ i.val := by
          intro h
          rw [h, simR_at] at ha
          simp at ha
        have how : C.output ≠ n + 1 + A.length := by
          intro h
          rw [hfin, h, hw1 B] at ha
          simp at ha
        refine nodep f i hdep C hev (fun k => k = i.val ∨ k = n + 1 + A.length) (Or.inl rfl)
          (fun h => h.elim hoi how) ?_
        intro j hj hSj k hk hlt hr
        have hj' : j < (A ++ g1 :: B).length := by rw [← hAB]; exact hj
        have e : C.gates[j] = (A ++ g1 :: B)[j] := List.getElem_of_eq hAB hj
        rw [e] at hr
        rcases lt_trichotomy j A.length with hjl | hje | hjg
        · have hm := get_mem_left A B g1 j hj' hjl
          rcases hk with hk | hk
          · exact hA _ hm (hk ▸ hr)
          · omega
        · exact hSj (Or.inr (by rw [hje]))
        · have hm := get_mem_right A B g1 j hj' hjg
          rcases hk with hk | hk
          · exact hB ⟨_, hm, hk ▸ hr⟩
          · exact hB' ⟨_, hm, hk ▸ hr⟩
    cases hcg : ctrl g1
    · exact key false hnc0 hsub0 hcg.symm
    · exact key true hnc1 hsub1 hcg.symm

def f_m5s4_4243621888 (x : Fin 5 → Bool) : Bool := (4243621888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4243621888 : List ℕ := [0x16d2001b20000000000000000000000000000000000000000000008800007400000000001b28000000000011d69a0a00000000000000000000000c00c30003240000000000000000000a200033b00000000000000000000000000000015f00092800000000000000000000000000000000000000000000000000000000009300025800000000d9c00000000848000b002600013b6b00000000000000000000db0003a800000000000000000000000003469c565ec000000000000000000010c01b588158d5800000000000000000000000000000000000000000000000000000009200019c0000000000000000000000000a2698155ee80000000000000000000e483d4546fc00000000000000000000000015b6967680000000000000000000000e40e80000000000000000000000000000e38826946f8000760ea1d039800000001982b36646f547a9552ca4d4a058000000000af7380011c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea00000086c00156000000000e20007c856000000910000007e25c8001fe3f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd0005246914729c6a0688d00000000000000000000000000000000004001c80025700000034bce0000000035f000e9400000000e9c00000000ec13f29d54400000000000000000000000000032a0000000000000058400000276000f8800000000000000000000000000000000000000924000002d869c00000000989482140c01ecc291830860c00000000548000004a0001b6800000001b818e00000127000000db8003951f4168be8b60c823c4089f0000000000000000000000000000000007e400000000000e98f080000000132361000f34003a400096400000000b2d3e8000007600000000000000292000000000004ac000000000000013e0000000007f0000000000018d420000f480071a3780000000086866a0f41c8350620b0006b0001695f44b4d88000000000000000000000000000000000000000000000000000000000000000003cf0000000000000000000000000000000007bc3900021f000001790005740000010000000000000000f11e1800000000000000000000000000000000000000000000000000000000000000000000000000002421327c0468980000000000000000000000000001f410b5f094c2e000000000003a8000000000e0000000001a6000000000000000000000000000000000000000002f35728e92580000000000000000000000000000000000057049000000000000000a81f8194908590000000000043c000ca80000000000000730b1d631db000b353406e0de310368c50000000000000000000000000000002da78a5b85d2e0000000002e85ce6d16c8df000000000003f016c0015a00000000000000001d599900000000000000000b2000000000002a95488a1bd883000001c8000000e3800000000cfce828c39ea2c000000000000000000000000000000000000000000000000000000000000000000002ca000798000ae0000000000000047c00000772000000000000000000000000000000000000000000000000000000000119b9651c4c8e98cf00000000000000000000007f8000330000000000000000043800281000000000000000000000000100000000000000d5000000000000000000000000035e49c00000000ca55402c44e63c00000000000c8800000000000007a8884001c307c9a4b3922000000000000000000000000096c5a800000000001177b2434000003841e1f6000000de8003790008800000073cb0503b9d0000000000000032c001d128c608c09454de07c1480b07605c0201202002406807,
0x10000000000000000000000000095e393c0000000000062c0000000000000000000000000000000000000000000040c0000000000000000000000000000004e1acb5300000000000000000000000001fc003bd00000000000000c5000000000775ac3520000000000000000000000000404003bc0000000000000000189000000385a8a91000000000000000000031000035197b310000000000000000000000000000e0800000cb0e69cc3967280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476000f1000000db0000000003ac002fe0009140000000000000261001014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c80c60014d8001360005989a0000000000000000000000000000000ec7f300800000000000000000000000000000000000000000000002b676a0000000000000000000000000000000000000000000000000107000bec00000000000000000000000000000000000000000000002bf0008e00000048600000000000000290004ca6780015c000000002470010180000000000000000000abc00000000000000000000000019c00093c0000000000000000000000000000000000000000000000000000000000000000016a800000bb40000000000000000000b5000131000000000000008700000000000000000000000000000000000039200000000000000000000000008f400000000f00003bf000000000000000019c33766ccd59a333000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500000000000000000000002aa3b800000000000bc0000007da000000000000000000000000000000000000000000000000000000000000000000000000007ca6ed4cbe10d8f80c999200000000000000000000000005c000260000bad2f800000aac0000000000000000000b78003b2000000000000000000000000000000000000f6800000000000000000000000000000000000000000000000000000000000000098c5187d70a46dbb000000a800000055c00000000000e08003e2000000000000004d501a67256f9800000000000000000000000000000097400000000000000000008b8002e65cae05720000007f00000000000000000000ab000000000001ba800000eb40000000000000000000e0c00000000000000000000000000000000000000000c9992b24646c8800000000000000000000000000000000000000000000000000000000000000000000000000308001ec000589180000007bc000ee2e60000000000000000000000000000000000000000000000000000000000003b61560003d095000000000000000000004c000000860000001ac00000000530003ae0000000000000000000000000000000007fc7b8f6800000000000000000000000046cfac0000000022800153508000000001ac00000000000000a6bd60000000028309cfddfb3f5000000000000000000000053c7de01800000a08000f4000844000000006e400000000000000004460000000000000000000000000000000000000017e2f85ecbc9c4000a24003412bc000ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034f13a00015000000d9800362000000000b80005c40036a6d000000363000000001b00001180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a280028d030bdc0e000,
0x10000000000000000000000000000de0000000002e8c77f4001ad000000000002d10000000000054200000391538ec5da27b00000000000000cac00000000000000000007a884134000000000000000000000000000000000000000001a01549200000026cd200011e0005100003705c00000000000000a89f5000001b036f00000000158560000002c5078000000bc2ae48c0020a0000000000000000000000000001f8000000b4cce800000001af201000000fd9fa00000000000000000000d9328ecc0027a6ba000000000007780000000000000000000e4c7f8000009e5aba2f0000011f8a17a40013c3392a8000000004320013b8f314e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d00000000000000000000000000f7c000003ce000000004bc3e4003e9000001011097000000000000000000266000000003f300000000000000000000000000000000000000000000000000000000000000000000000000000000001533d3482f187c0620000000000000000000000000001290000006dc342d85d8be400000000001fe8ed6fe00000000000000002dd3480000000000000000000000000000000000017b000000f7083000000000000000000000000000000000000000000000001ca00000000140bd56b129000245ba07c10a00000000000fb92321d0000000039f000f90001f36fc000002d0096001c58c0152b5d5909400000000000000000000000000000000000000071a5c000fd000000000000000c845ab8571000330000002df10cbf400229000000000000009511300000000000000000000d2bac000000002a5000000000fd6f800000000568c3000000000000000005300000000019c000c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b240000021e000000004784a000000000000971ae55a0000000000000000097000edc00000000000000000000000000000000000000000000000000000000000000000000000000000002bb3140001b0005dcee0000480000000000000000000000000001fd80000011438ac3000000000000000002f93d77600000280000000003af00000000000000000000000010040000000000000000000688fb3ff000000000000000000000000000000000000000003ea1d28dc0000023484c002ef000000000f506400000000000685601d600000000000000f5ce9387546000002092040adfc0890e0000000000000000000000000000000000000000000009684e2c253e00000000000f6ca587977400000275808000001b82d600000000000de000000000001110000009cdd4baa000000000000000013880000000000119000000000002904fd42800000000a087e000d008280068400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f0007a20000000000000000000000000000000000000000000000000000000d584f0006a000000000000000000000002e4000000000000000000000000000000b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd0000000000000000000000000000cf41080067c0000000062e00189b110000000000000000000000000000000000004cc003d500000000000000000000000006cdaa18c0000000000000000000000000370003be0000000031d00000000000000ce9e4000678000000000000000000000039c000000000000000000000000000000000000000000000000000000000000000298000000000000000000000000000000cb81180022c0000031c000c5400000000354000000000000000000000000000000201adb55,
0x10000000000000000000000000960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac4002e9000000000000000000000000000000000000000000000000000000000000000000000000002320006b40000000000000000000f8c002350000000000000000000000000000000000000000000000058c63000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000002ea000000000000000000000000000000000000000c399752e6e8a1968000000a500000000000000000000001fd712e21c53c1784000000007ce001c32f10000013fa0838a5e98f0393d0000000000000000000000000089b1f640c8536a6c4d69a8002340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc11140a5d9031772ea1102484a082108219d7000b6c000003cab30f21e3000000000000000000000000000000000000a69b8b72448dcd12ba25e8931d0a31346811539e017e49892b773bedf4000000000000000042a9d93a2724e0cb4790cc224294a10f11165007db18632c6801b1b0140017180006a76528b0527c0553703a01c0000030603c05804000000c1c12005018e8c0030800c0080a0003160bc008000d400000000000000000000000000000000000000000000af0000000000000000000000000000000000278000000000000009ac34000000000000010a000000000000000000000000000000000000000000000000000039700000000000000000078000000000000000000000000000000000000c2000000000000005900000000000000062000000000000010b000000000000c1000000000000000000000000000000000000140000000000000030402200000000606000288000000000000007e000000000000000c800000001810000000000000000000042000000000000001180000000000000010000000001808b10000000000000011c00000000c000d0000000017f826000c3984b0f50e00000000000000001042ba0000000000000000000000000000000000000000000000000000000000000000000015e8000000000000000000000000000d1c000002380000000033e3d800000614000cd14f2cc00000000000000003cc36cb3c00000000000000000000000000000000000000000000000000000000000000000000000000e64002170000004700000000016822000000000000000000000000000000000000b707b96a00000000345000001e5a2c364000000002fe000000f02609000000050c00000000000000003ca000000000000007ac001600000000000000000000000000000000000000000024d2a039800000228000000d700000000030066000000000006406d1a9000000003460000005a0b73e800000000310000000770a814c00000000000000000000000000000000000000000e30cd93900000000344000001e4a2b26e0000000022a000000ca1ba59400000000d0c000007086592a800000000e300000044097ab70000000005e0000007789047c000000000ae000000d33aa000000002580000000064e739941c0736000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae00056a000000002aa36000000616001ca0a410e000000007de0000000015a7fc00000000000000000000000000000000000000000000000000000000000000000000000000000000bb692001c780030ce8020038,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d5a45bc9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c6d400000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4243621888 : List ℕ := PEqualNP.Library.LRAT.unpack 11 c_Kw_m5s4_4243621888

def c_Sw_m5s4_4243621888 : List ℕ := [0x16bb180000bc454a50c1b31c428a6f91880020060050cd8a626b36900500914700713e6bb144000bc454a50c1b11790111b71cf1b528b1b31ce1b128a6f91880020061b92140091790050cd54b0ae7a51cd0b00080af0f27671402660162691c441332b4111cc40f1cb40d1ca40b1c926527a25f26c25d20726326e95326a26126d5e12895f72885cf2115c82175d817f5c01c85d72875bc1c75ba1c68a626b7e52167fb2867d31137cc1877dc17e7c41147db2857c01c57be05d3690051bb0010070130b518610a11246e26926b0150b3007c7113d64c06963600e62f03062c21562401061f01861701f613046611019a26000cc72fe000bc45b93672c11400080b11850af0f278e14676720e0b3007c7113d0005e05b92650b427a0080b11430af0f277c18476720d0b3007c7113d0005ce5b92630b426e32a7843290b00080af0f276720c0b3007c7113d0005d65b92610b426d0080b11430af0f277c18376720b0b3007c7113d0005ce5b925f0b426c0080b11430af0f277c18276720a0b3007c7113d0005ce5b925d0b420701e41717741511041901dc7113d00041241040e40c40a2690b41c40111b71451b51811b31801b11446ba2840040060031401b92140091791bb00100701386917d50c0cc000bc47673672c126714027d52d27f78627a6da2800ae0080b114377c2135222126d13281b80111b31c41b727e1b52071b11795cf2115d817f36128336504d3630f335f2107d31137dc17e87f08987928287328110a1120b514246e2690b3007c7113d62f030624010a26000cc72fe0003672c12671ba0091792801b80116db27f1b31c41b727e1b52071b117900800600314086917d36600a3652ff36326e36126d35f26c0050cd8a626b3690051bb00100701354b0ae52c27d51427c51027b50e20f51c17c50c0ccbc503426601626926a7a532726520e26320d26120c25f20b25d20a78627a76e27976a2787682779142767762097660f20ae0080b132626b0150b3007c7113d0009535f65d95c95c15bd5bb5b90b426a03d1b60116cb2081b31c41b52071b11790080060031401bb0010070131b927586917b000bc451d50d36536236035e0042ff0111b50771b31c46c32741b11790080060031401bb0010070131b92731b70f186917a000bc451550d36336035e00426e2061b20116bf2721b11790080060031401bb0010070131b92711b70cb1b5141869178000bc451150d36135e00426d2706bc0ca0080061b00110031401bb0010070131b926f1b71111b50f01b313f8691c3000bc450f50d35f00426c32536600a36532436332336132235f3210008a636826b01e41717740d17640f20541117541320441511040b17441901dc7113d0009152690b426a26e46726c46932046b31f46d31e46526b46326a4612692c031dc7113d47126dcc72fe00046e26903a2b30572bb0752b90742b70732b50727bc0567be05d10a00f1070ef98a31c10502f98131b46826e46b31a46d3192bd0092bf002bc4014c1a13d2c131846f3174612ff46330046530146730262f03062401061101960f02547126d2c303910900da26000cc72fe000c7113d03a2b30572bb0752b90742b70732b50727bc0567be05d10a00f10502c99331610707697a3152bd0092bf002bc4014c1a13d2c126c63600e61f01861101960f0252c303910900da26000cc72fe000c7146730203a2b30572bb0752b90742b70732b50727bc0567be05d10a00f10502f9813141070c99723132bd0092bf002bc4014c1a13d2c126b62401061701f61101960f0252c303910900da26000cc72fe000c7146530103a2b30572bb0752b90742b70732b50727bc0567be05d10a00f10502c99331210710f96e3112bd0092bf002bc4014c1a13d2c126a63600e61304661101960f0252c303910900da26000cc72fe000c7146330003a2b30572bb0752b90742b70732b50727bc0567be05d10a00f10502c9933101070ee96c30f2bd0092bf002bc4014c1a13d2c126963600e61101960f0252c303910900da26000cc72fe000c714612ff30ea2330da2530c56230b5ea30aa2704c640309a2130805c3070b230610830550c13e00602ebc4014c1a13dc70304a29303a1f302a1d301a1b300a192ffa172fe000cc72fe,
0x10ca3630f336706a35f14b87b1d1bc518a6c50786bd11887314a88b05e00052e51e51651250e1ba00520417741601e41320441511041901dc7113d00041040e40c40a2690b41770111b91d01b51811b11446ba1471b71cf1b31ce6f929754a17900050c1ba00914736a7d203210400f10714e7ee36964104c62401010900da26000cc72fe0002bb10a2703687e402110400f10714e7ee36764104c63600e10900da26000cc72fe0002b910a20e3667d514f10600f1050f57f136564204e62704f10900da26000cc72fe0002b710a20d3647e10f610600f1050217e536363600e63306010900da26000cc72fe0002b510a20c01e4171774132044151102680162672704111cc40f1cb40d1ca40b1c995326a25f26c25d20726126d26527a26326e5c82175d817f5c01c85bc1c75ba1c60b51865f71885cf2112c003a5b82715d720a5e120b2bd2967cc1877dc17e7c41147c01c57be05d10a1c42b92952bb2942b52932b72925231192b30576d018e41901d26b015c7113d62f03061f01861701f6130466110192c3039a26000cc72fe0007bd2be1b10091c40327d302610400f2bc03a2b92952bb2942b52932b72921071d42b31492c111246e26962401060f0252c303910900da26000cc72fe0007bd5222be10a1c43627ef14e10600f1050f57f136164204e64104c10900da26000cc72fe0002b310a1490060030470051186e30ce6bc0ca1b01c451736051f18d77935f52f35e77135d51329176d35c5401d379a35b5ca35a7893595c23585be35750f18c7693565ed35597c3545da3539743529703515ba35099f34f59734e57434d98c18b58434c56c34b56834a96c29046c1495643490091425340d152205f26601626314d25f0d025d0cf78e34826928f26507a26111777c3477f13467ce3457de3447c63437c234200713e5790af2be03a2c11860b40080b11cd0af0f25cf2115f71885b82715e120b2bd28e2b30572bb0752b90742b70732b50727d31137bc0567be05d46e26926b0150b3007c7113d64204e6310b162401062103e61908b6150b061101960f0252c3039a26000cc72fe0007a550c10b13e0111b926f1b728d1b31d23670891b502b6e204787e0f46d00310020060051c41bb001bc502e00054153552e52351e5165121b00080061c403553418900808a6e31d21b20111b70cb89107936000a1b926f36900536514c1b51163630f336706a35f14bbc518a87b1d16c507887314a88b05e00052e51e5165121ba1b00051c43415a134046c1492be03a2c12887fb2869a833f2b30572bb0752b90742b70732b50727bc0567be05d46e26964c06961101960f0252c3039a26000cc72fe0005f72bc10b1880111b91d01b71456ba1470080060031886f820c1b31c41b527d1b11790050cd8a626b3690051bb001bc502e00713e00054a50c17933e1b80111b71cf0006f81ba1b41b21b020c33d58b28c46c1492be03a2c128999233c2b30572bb0752b90742b70732b50727e52167bc0567be05d46e26963600e61101960f0252c3039a26000cc72fe0005e12bc10b20b33b58133a46c1492be03a2c12877db2859883392b30572bb0752b90742b70732b50727bc0567be05d46e26962c21561101960f0252c3039a26000cc72fe0005d72bc10b20a3380b417726801626520e26320d26120c25f20b25d20a41601e41533741333641133540f33440d33340b3322670cc7660f291427641901d26b015c7113d0005b950c0af0f200a36717d36517b36317a36117800086936835e27333156333046c1492be03a2c132f96b32e2b30577bc05646e26960f0252c3039a26000cc72fe0005b82bc2ba2b82b62b410b27111546c1495790af2be03a2c121198032d2b30577d31137bc05646e26962401060f0252c3039a26000cc72fe0005cf2bc2ba2b82b62b410b21127050e20f7682770ae0080b118578e1485341896e30ce6bc0ca0b3007c7113d0005e05bb2671b10b400927027536400a36327336127135f26f369005000bc43661b926f32c36400a3690050091473630f13610cb35f1116bb145000bc450c3661b727e28b6f91880020060050cd8a626b36900500914700713e6bb181000bc454a50c1b527d0060031880050cd8a626b36900500914700713e6f81ce,
0x140d17640f20541117540b17426801625d29526529b2612a025f2942632990b528726b015c7113d0005e15d85cf5ca5c85c05bc5ba57426629c29b78629c0b00080af02d77d07a0b3007c7113d0005d85cf2650b429b0080af02d0b119377d11776e1d70b3007c7113d0005cf5c02610b42a00080af0370b115678f14d7760630b3007c7113d0005e15c82630b42990080af0370b10a078f0cf7680dd0b3007c7113d0005e15ba25d0b42950080af0370b10fe78f0d076a0fd0b3007c7113d0005e15bc25f0b42943791b80111b53786c03771b72a71b32261b118e6d11190080060032931bb001007013bc51d800058a52351e51250e3bf2bf21020e20a1070590042932a287a14c36400a36122286f22136900536708936315235f0fa6cc2206c021f009119bc51d887e0f41b02806d003100058a52351e5123bf2bf21020e20a10705900329300f1071951050217c215a7e501756822558b0f705800c05b28d10b1137d20af57828b7390977260587161987120822060032093768d43758c437421128a20d2a621300405d00bc1b0028e719263600e6240106150b010900da26000cc72fe0003b72bf20e20a05e29200f10708f1050217be0817e50175640fc58b2a563600e61101910900da26000cc72fe0008e67387132bf10a05b28d37305800c05b0900008d572757805e05c28b3723b60283bb3713bd3703bf2993c10233b52243b9223000c1a21105e28a0dc10600f7c403c10503256a1977d301257909f10b19672605871915962401061701f10900da26000cc72fe0002bf20705f28908f10600f7be0811050325642a47d301257909f10b1967260fb7132a362401061101910900da26000cc72fe0002bf20d05f2882a126201626936f7862a077836e2650b526108e25f08025d09e77603b26b015c7113d0005d85ca5c85742660b528700a36514c36122235f0fa87b2a286f22100914751f1585131d950d07d3690051bb0017cf0b67c31953670893631526cc2206c021f6bb144bc500962103e6150b0a26000cc72fe00087f2bd1b11070032860162632a12690f92650b526108e25f08025d09e7862a077603b0b42852672805ec09d99e11b7f109c5970f874521e20600320d21d20919472521c8d229f00509b5201d551929e87c0d587529d36400a50d07d36108a35f13f6ce1906c60b46bb1805350471b227f6e31d25e00201b926f99208d3690051bb0012130045cd0d45cb07f5c90245c107e5d90db3670893631521b502b7e5017009119bc51d857301a5770dac1b00297f18f7d10d997d0b397b0767cd0539730c998b0ef87e0f46d003146e26926b015c7113d64204e63600e62f03062305062103e61f01861701fa26000cc72fe00058a5233bf2bf21020e20a1b010705900328017740d17641117540b17426801625d36d25f36c2611d740f21b26529c26306376f19391d0d877915777b15078729b7771560b00080af28526b0150b3007c7113d0005ed5e15d85cc5ca5c85c058a5342660b42851d626401641201e26917740f36b26314d25f0d026121a25d15541529a41706241109a40d0b240b09978e03779a0d794815493c03f41901d26b015c7113d0005ed5e158a5342660b40af2851530b40085b90d30af03796b0d278f0d10b12757670cc46e2690b3007c7113d60f025a26000cc72fe0005e153452350c2671b010700428007d50c27e6bb1451b60111bb001000bc43661b81b41b21b000327f28d1b60111b31d21b10ce0006e31ba1b81b41d22993be0282100033bb06b3b71923b519120d09820908c2070973c10232130048e60f7738061000c1a58b3bc3b820e20a05e05927d0283bf2983bb06b3b71923b51913bd07c3b911a8e60f78d407b00058b5795343c005927703692b0515ce0225790af9800d646e269624010a26000cc72fe0007d24172bf1070af2760d536400a87d1d536108a35f13f6ce1901b20111b727e1b926f3670893631521b502b87e0f46d003100200600914752115150d21977b1507672185cd0d45b90d33690051bb00100701397f18f96b0d2bc503446e26962305060f025a26000cc72fe0005232671b01070b100427518953503500808a6e31d21b20111b70cb89107936000a1b926f36514c3690051b51161b1,
0x10245c107e5bb0e05d90db9800d699e11b97d0b37cf0b697b0769730c996d0ee98b0ef10600f1050f52631e87d30127f109c7681d05790845970f805800c05b21405f2a45411276ef1e51b41d21b9181009275bc518a05d00b1bb2327450e3727064713227c1b00246e26926b0150b3007c7113d64204e62f03062401062103e61f01861701f61101910900da26000cc72fe0006e35642bf26620b10a0032140162632382650b526108e25f08025d09e7a512b77603b0b40080b119f92c2375c902452423697b0528802357cc01a36400a5720bf0af1543672348ce12a9491e12691103ba0284141e73bd07c3bf1298d41288f21e65d10a55780122bd02959609c5ec09d5f61045411279830e57d20327f00f599e19e9a81033630a435f0f03611416ef1e56d212610400f1b41d21070dc1b91813690057d40927c403c3b90be21128a3b71253b51243c1023009275bc518a57a0e456a08546b233c1b0021bb2327450e372812372706471805a46e26926b0150b3007c7113d64c06964204e62704f62401061f01861701f10900da26000cc72fe0006e32bf26620b10a05e05b00321401e4111e440d1e340b1e226201625f0bd26928f4151e141319d40f15b94815441727692a03677c02d0ae0080b11d05c510297738b58a0177e408d9930202612a026529b5e129c0b522e5ce0225ec09d5cb07f5750335c90245c107e5bd1005bb0e05d90db9800d699e11b97d0b37cf0b697b0769730c996f10f96d0ee98b0ef10600f1050327f109c7d30125970f85790847450e372706425d0dd46e26941901d26b0150b3007c7113d64204e63600e62f03062401062103e61f01861b08361701f61304661101910900da26000cc72fe000c1a7685402bf26620b10a0591d001626306325f1e02690bc77715677319c78f18526b015c7113d0005e05c85c458b26626426025c0b11d021436626f000bc41b900818100c0592b105b38a0008ce72057305e05c1800111bb0011b92b01b7231000bc43be21020b1b41b21b01451d01b80111b71451b51811b31801b11440006bb1ba1440111b91d01b71451b51811b31801b11446ba07d50c1470001ba00900327538926001626538826338726b015c7113d00041241040e26826625e25c0b52223866cc22000400600910151f18d51d0597792af7771220ae0080b10bb92419b9262ae41601e4150430b50ba78e14840b04240d04140f0404110494130486cb12141901d0b3007c7113d0005e35e15ca5c85755735352671b10060022202a558a0177e402110400f10719a7c809156e0e205a00c05922110b1137d20af57828b05f3858d438473908c72612072419471c0b98e706b63600e62401061b08310900da26000cc72fe0003bb3b62bf20905c22100f1050211070d97e50177d00da58b0f757621c8e706b8d22ad63600e62305010900da26000cc72fe0007253bb2bf10a05922100320711f20d1df20f2302112242091de213004c1b014000bc43be3b520a1b321f22151329186e2226c021f76d1dd5bf1dc97138336000a36522f89b2ac35f0fa6ec11e1b027536708936315287e0f400200600914753f0e150d2197990a37672183690051bb0010070135eb0b85b90d3bc503499d19996b0d246e26964104c6150b060f025a26000cc72fe00052351e2671070b100420f05192a11d41601e0b00084150430b522e76920f0af02d77d05f40b04240d04140f04041104941304826629c5ce0229800d67d301257907b8d50a252329300520450f38251f3811bb001bc51d85132ab51722d52f2aa3be0283b93803bd2a93bb1db8f137f8e137e8d137d3b537c8c137b8c922c8c52255e002058511c5950b75cb07f5750335c902456d0a15c107e56915a5bd1005bb0e05650815d90db99208d7df22b7ef14e97d0b37cf0b697b0767c722a9730c97c319596f10f96d0ee7bf08f98b0ef10600f10502110b1147e50177c522958b06156b2287420ff7390977320df7221da71a0de71915971619820600320d2a320937a3c102321300421128ac1b00220f2a820b22746e26941901d0b3007c7113d64104c63600e6310b162f03062401062103e61f01861908b61701f6150b061304661101910900da26000cc72fe0007133b62bf05e0591d8177,
0x10db98b23f9342b57dc0c246e26962f030a26000cc72fe0005834172bf1050b12930e05ba23e96d23d91623c7be08146e269611019a26000cc72fe0005654172bf1050b12910245c80bb97b05292419b7cc01a46e26961f018a26000cc72fe0005734172bf1050b128f1d21b91811b502b0092756e20476d00311bb0015340d152205fbc503478e03777c02d0005e15cf2670af00323200320916320d06e20708220f1a57151a47210a87130fc7311a305a00c05923221128a05f27d20b21450d07d6bb1441bb00121300405d00b5830c257301a5670e7565081bc5034c1b0027dd12f7cd0537c112e7bf08f62f03061f018613046611019a26000cc72fe0002bf2671070032142b371138f5632b221000320f06d20906c72004a57301a2130047cd0537bd1d4c1b00220728920d28861f01860f025a26000cc72fe00050c2bf20a10705f27d23205f09f7260845780127d220f0b51537670cc50d07d6bb1445b90d31bb00196b0d2bc503446e26960f025a26000cc72fe0002bf2671070590032320283b51df3bb1a220c0032091623bf0a25230316d102b1b41d26e20475340d178e38e0b00080af03f5e002099208d93d0627e501758b27d2070827131d83b729220f0a73bd07c3b911a7260848d407b57801241601e7d220f4150430b51537670cc1b918150d07d0092756bb1445b90d31bb0013c102321300421128a20b21496b0d2bc503440b04240d04140f040411049413048c1b00246e26941901d0b3007c7113d63600e60f025a26000cc72fe0002bf26710705e05900323200a36716135f1ee3631ed3611ec3650d589b12d8851a187d1a000420f52205f52115151f18d53f0e152916077c11d77b1507791577990a37831070b00080af27692b0515cd0d45cb07f5eb0b85d50e636900541601e5ce02297f18f97d0b399d1999871eabc503440b04240d04140f0404110494130484150439800d65790af46e26941901d0b3007c7113d64104c62b0c062401062305062103ea26000cc72fe0007d22bf2671070b420f00a3611ec3650d53670898851a187d1a03630c135f1eb87e0f400420f89c23b52205f52115151f18d5291605401d377c11d77b15077915778310779a2b40b00085ce0225ec09d0af2769800d699e11b7d301294923a7f109c92b0515790845970f841601e05800c41504305b0850b515305f2b35cd0d45cb07f56b03c5d50e65b90d35632b297f18f97d0b37c50dc9871ea96b0d27bd1d410600f10521471138d10b13e7a40ae7670cc54a17950d07d6bb14405d00b3690051bb001c1b002bc503440b04240d04140f0404110494130487450e372706471805a46e26941901d0b3007c7113d64204e62b0c062401062305062103e61701f60f02510900da26000cc72fe0002bf26720b0032141d21b502b6e20476d00315340d152205f78e03777c02d0ae0080b11e993010641601e4150435d50e60b512b98715f7a40ae7d815e54a17957e1051b918150d07d05a00c0092756bb1440590f805f0a61bb00105d00b5ce0225e002059609c5a015d5f6104bc503440b04240d04140f04041104941304874e12c7450e372c239c1b00298002f99202c7f00f57fa15c9a810346e26941901d0b3007c7113d64c06964204e63600e62b0c0624010a26000cc72fe0002bf26720b1050032140162632382650b526108e25f08025d09e7a512b77603b0b40080b119f92c2375c902452423697b0528802357cc01a36400a5720bf0af1543672348ce12a9491e12691103ba0284141e73bf0a22bd0265411275230313630a435f0f03611416ef1e56d21266d102b1b41d21b9181369005bc518a5d10a59830e57d40923bd07c57a0e48d412805a00c3b90be21128a0590f805f0a657801259609c5ec09d5a015d5f61047d20327f00f599e19e7fa15c9a810310400f10708f7be0815642140092751bb2323b71253b51243c102305d00b74e12c7450e372812372706446b233c1b00246e26926b0150b3007c7113d64c06964204e62704f62401061f01861101910900da26000cc72fe0006e32bf26620b10a00318a17740d17641117540b17426801625f38c25d15540f15b79a0d792a0360ae0082612a026529b0b52870b10a05ce0225ec09d5cb07f5750335c9,
0x16d02126e218900800600307d0050cd50c17954b0ae5351485232137a51cd78f18577d1431b926f0b00083671400b51860af2095b82715cf2112c003a5e120b5f71885c82162bd1aa7cc1872bf11305d00b8a626b6bb144c1b0143690051bb0012b30572bb0752b90742b70732b5072bc50347bc0567be05d77717c00702a0b3007c7113d61f01861101960f0252c3039a26000cc72fe00051c26710b1872287191f720c00320f06d20b0c320906c2070c472009305800c21128a05f19605b11356a2295722c32130047cc1877c4114c1b00261f01861701fa26000cc72fe0002bf10b05c11300320f06d20b0c320906c20d1f720715972009371822805800c21128a21300405d00b05f19605b113c1b00256a2295722c32be03a2c12172b30572bb0752b90742b70732b50727cc1877c41147bc0567be05d61f01861701f61101960f0252c3039a26000cc72fe0005c82bc10b21621610b13e7a40ae54a17950d22086927335f13f369005009101bc50346cb1660006e257757351c2be2671b313e28400400600307d6bb1441bb001007013000bc486850d00822000a36704b3631f63650d588d2c28752c187d1d50020060050705210e951906653101c7d10d97c919a7e10f610600f10521636108a0091013690052bc03a00702a35f13f6de0656ce1906cb1666c60b46be206bc50342b920e2b720d2b520c2bb2702b31492c111246e26963306062305061b0832c303910900da26000cc72fe0007a56e257757351c2be2671b310a2160d497f1a85cc1f47d00e977a1515202bf0ae0080b11075d50e698715f7d82497821605281f56d61a91b20111b739d1b139c92824641601e0040064150430030470b512b1bb00100701353401b5f61041b918140b04240d04140f0404110494130481b52c0bc50097e40219a810346e26941901d0b3007c7113d64c06963600e62b0c0623050a26000cc72fe0007a56e26cf6bf5772bd2671050082160111b51261b703d1b31906d30e86cb06f6cf2bf0040061b91810091ce54a39b1b12207a439a5e239952524851d05952115177f24777712277b1f492c2be92419b92824641601e1bb0010070135340d1003232415043bc503426601626917725f0d025d0cf41109a40d0b240b09941319d40f15b26507a26111778e03793c03f92a03677c02d2632990ae0080b52380b12169943985d10a59830e57d409257a0e47282b75cb07f97d1f37ce0335741f27223975cd0d45c902497f1a897b0527d00da7cc01a5ce0225e00205f02bd5f61045762455720a858a01798002f7e402199202c9a22bc9a810372421d72006e46e26941901d26b0150b3007c7113d64c0696462bb63839663600e62704f62401062305062103e61f018a26000cc72fe0002bf20d10505b1cf1cf1b60111b31ce1b93956f92971b51316e32ba00054b5351ba1b00091ce0060050cd00307d8a626b6bb14450c1793690051bb00100701300914254b0aebc503426601626323825f08025d09e2690bc2651462611a777603b78f0ba7a512b26b015c7113d0005f75f15e15ca5c858b0b52382160b503b7771565c902497b0527cc01a5720a872006e46e26961f018a26000cc72fe0002bf20d1050b105b21601e41504340b04240d04140f0402660162693944132449473932651f125d24325f1f04112422611a67990a378310792d19f77f0a92632997771565eb0b85d50e65d10a55c902499d16598715f9830e597b0527ee0b77d815e7d40927cc01a5e002059410857e10557a0e45720a84172a299202c7422b972c2b87282b772006e46e26941901d26b015c7113d64104c63600e62b0c062704f61f018a26000cc72fe0002bf20d1050b40b105b21600320f24120b1ef73924058b28c7e521620d0fb2091202070587270905790af7d311321300421128ac1b00205f19663600e624010a26000cc72fe0002bf10b05b11307e5c00d897316491c1307c403c56a08571805a20a00321128a20708205f04a20d06e20916320f1a52130047130fc7210a87151a47311a3c1b00256529157328f5672a158329346e26961701fa26000cc72fe0004172bf1050b105b2a23929183915bd10096f2b67c00e746e269613046a26000cc72fe0005674172bf1050b12a13905d9,
0x12fe00057250c2bf05f0f200320f06d20b0c320912020705872004a72709f21116720d28805e0f205907558a07457307d41601e5780124150437d20730b5142766219008220869072369005213004bc503440b04240d04140f040411049413048c1b0025e005741901dc7113d00077750d2bf26707405d5830c256b03c5670e75650817dd12f7c50dc7c112e7bf08f10600f1050cd05a00c05d00bc1b00210b05662f03061701f61304661101910900da26000cc72fe0005e15722bf26705e0580090f22a71b60111b51316e32ba1b92c91b32261b118e6ef2c86d11195401d352205f5340d179a0d777c02d78e0370ae0080b12a241601e4150431bb0015ce0225ec09d0b5142bc503440b04240d04140f04041104941304898002f99e19e46e26941901d0b3007c7113d64204e624010a26000cc72fe0005e12bf26710505b0090cd1220ae0085c90240b128f97b05210400f10705392419b7cc01a10b05646e2690b3007c7113d61f01810900da26000cc72fe0007775734172bf0b407d00321128a20d09820908c20709705f09f20f0a720b064213004738061726084000c1a58b5790590752185b90d396b0d20b000810600f0af03f10502193d0627e501710b05646e2690b3007c7113d63600e60f02510900da26000cc72fe0007675e158a4172bf0b407400f10720f10503210b05662401010900da26000cc72fe0007d22bf2670b407300320d09820908c20709720f0a720b06473806172608405805d21128a05f0575780127d220f0b514200822050c0730b115658a0175830c25750335c902457301a56b03c5670e75650817e408d7dd12f7cf0b697b0767cd0537c50dc7c112e7bf08f86907210600f36900521300410502cbc5034c1b00299302010b05646e26963600e62f03062103e61f01861701f61304661101910900da26000cc72fe0007775e02bf2670570c320a27d72004a05e05d05927753514878f39f93c2c757801241601e0ae0087d220f4150430b515358a0175830c257301a56b03c5670e75650815b90d37e408d7dd12f7cd0537c50dc7c112e7bf08f96b0d210600f10502c3c102399302040b04240d04140f040411049413048c1b0027670cc10b05646e26941901d0b3007c7113d63600e62f03061f01861701f61304661101960f02510900da26000cc72fe0005e050c2bf2670b007317d36600a36517b36317a36117835f1c300086936807200320f1a520d06e20b05a2091632070827311a37210a87190857151a47130fc05a00c21300405d00b21128a000c1a58257256a56656405e05805d00f10515c1070537fb15d7cc01a5a10a657204a74e16872106d20e00320b2c62092c572239e207289213004c1b00221116720d28810b05664c06961f01810900da26000cc72fe0005742bf05f00905711305d00bc1b0022be05600010b05607d77605951c1872660162691774111cc40f1cb40d1ca40b1c995326a26326e26527a26126d25f26c25d2075d817f5c01c85bc1c75ba1c60b51865cf2112c003a2b30575b82715c82162bb0752b90742b70732b50727dc17e7c41145d720a5e120b5f71887c01c57bc0562bd0cd7be05d26b015c7113d62f03061701f61304661101960f0252c3039a26000cc72fe0002be10b05600a36717d36517b36317a36117835f1c386822050c28e0092963690057bc056bc500960f025a26000cc72fe0002bd10b0cd00a36517b36317a36117835f1c38682200090cd51427c51027b76e27976a27850c0f20ae0080b107d1b926f8a626b3671403690051bb001007013bc50342660162691774111cc40f1cb40d1ca40b1c995326a5d817f5c01c85bc1c75ba1c626326e2c003a5b82715cf2112b30572bb0752b90742b70732b50720b52c47dc17e7c41147c01c57bc0567be05d5e120b5f71885c82162650b526108e25f08025d09e26b0150b3007c7113d62f03061701f61304661101960f0252c3039a26000cc72fe00077751d2be2bc10b07d2061b20111b11c46bf2721b50776c32741b703d6cb2080007bd51d5155112be1ba1b80090cd1896e31d21b502b6d021200800600307d0050cd5232136bb14450c17954b0ae7a51cd53514878f18577d1430008a75f65e05ce2671ba1b80b100607d02b1b41d2,
0x10b505757801258a0175e00202650b526108e25f08025d09ec1b00226703450c0737d20327e402199202c46e26926b0150b3007c7113d63f10963600e62704f62401062305062103e61f018a26000cc72fe00077751d2bf1050cc00320f140213004c1b3a220919472524520b1232112cc05f04a20d06e3bf1343bb12a2071da7290e47210a88cf0bf7231f200059257a57657457251d3c005b07d00320f16c2071da20919420b1234172a220d1cf7231f27252457290e45750335770da57b09205a00c21128a7cf1f37d11a87d50e505f0f297c07f97e0d49820a557301a5ca1575cc1505d00a97cd0520b000897a0240590750af0375c829957801258a0175e00207d20327e402199202c10400f10707378f14d77e16b77a24f77824d2620162690740b505721300405d00b2650b526108e25f08025d09e267034c1b00210b05646e26926b0150b3007c7113d63600e62704f62401062305062103e61f01810900da26000cc72fe00077751d50c2bf07317740d17640f20541117540b174c7113d0002690b40742767d301241601e57907541524e41324458a0179251229470867e408d0ae0089930200b11575e12994111e440f2cb40d1e340b1e27980ab77824d26201605805d2690f905f0f20b50575830c25cb07f5c902457301a5eb0b856b03c5670e7565081267034c1b0022650b526108e25f08025d09e7dd12f97d0b397b0767cd05399d1997c50dc7c112e7bf08f46e26941901d26b0150b3007c7113d64104c63600e62f03062103e61f01861701f613046611019a26000cc72fe00077751d50c2bf1070732875cb07f5750335d90db97d0b37cf0b698b0ef10600f1050575c92c42650b526108e25f08025d09e10b05646e26962f03062103e10900da26000cc72fe0007772bf2660b505718426201677d1352690bc78f0ba5ce02258a0175e002098002f7e402199202c46e26926b015c7113d63600e624010a26000cc72fe0002bf26626426025e25c1050b50570d35b815396b0d27670cc10600f1051039a91045f712b0b40347a40ae54a17950d07410b05646e26964c06960f02510900da26000cc72fe00077751d2bf2670340111b71ae1b50771b31a91b10ca6d30e86c316a6d71f56bd1185252485152ca52916050f18c77f0a976f1937831077690a00040065d10a55c107e5d50e65bb0e000321498324c9730c99871ea96d0ee0b000810600f0af03f10502193d0627e501758b07505800c05b11305f0f257307d1b91810091471bb001007013bc50345e00575780127d207305d00b41601e40b04240d04140f040411049413048c1b00250d07441504310b05646e26941901d0b3007c7113d63600e62b0c062704f61701f61101910900da26000cc72fe00077751d2bf2670b403407c3bc0288d41283b71253b51243b90be72706420a00320711320f1402091145780123c10232130043bf1343bb12a20d06e21128a7d2073c1b0028cf0bf7210a80005e157251d2bf2670b405e05b0081133a13bc0283b73a03c10233b924b3b5230000c1a3be3ba20f05e14000a36704b3631ed3650aa36107935f09488d0448851a18900350040065310715291605340d100323278b0c678313378e0375dd1320ae0085d50e65ce02298f1690b12a198715f98002f10400f6e31d29380eb1070f69301067d815e1b91811b51623690051bb00100701341601e7e008757e1055661a4bc503440b04240d04140f04041104941304841504358606773405b72c24a71416310b05646e26941901d0b3007c7113d63306062b0c062401010900da26000cc72fe0005e13be2bf2672102090b405b0081141ad00400653f0e10032327990860ae0085eb0b85ce0220b12a299d16598002f10400f6ec11e10708f1b00119460ea7ee0b77be08141601e1b71ac1b311f1b91811b50c51bb0010070135941085640fc4150435e0057bc503440b04240d04140f0404110494130487760597420ff71208210b05646e26941901d0b3007c7113d64104c62401061101910900da26000cc72fe00051d3be2bf2672102070b405b00811327d10600f10515c7fb15d5a10a674e1ab21000321300420f06d20b0c320906c2070c454a179c1b00272004a20d28810b05664c06910900da26000cc7,
0x1000cc72fe00057351d2bf25c14324e41401e4131d641124240d2d440b2d340f21b26401692d19f9212d291f1fa91d0d82612a05d10a55c51025c31375c107e9830e59771389751369731647d40927c80917c60a17c403c57a0e456e0e256c0c756a08525f0bd72812371c16d71a1b371805a20a00320d1cf26907405a00c9250bb0b503b0590755c90245ce02257801258a01741728f97b05298002f7d20327e402110400f26705926306321300405d00b21128a10705320f1422090f2207081777034c1b00205f09e7cc01a10b05646e26941901d26b015c7113d63600e62704f62401061f01861b08361908b61701f10900da26000cc72fe00057351d2bf25c0b11430080af0370b105c78f0d078a06825e01626114225d1135db1b298d1b17de11c5840ec7323a72650d32690745dd1320b503b98f1695c90245ce0225e00207e008797b05298002f99202c58606710400f05a00c10705326705926306305d00b0590937cc01a777034c1b00205f09e73410a72106d10b05646e26926b0150b3007c7113d63600e6330606310b162401061f01810900da26000cc72fe00057351d2bf20f1420080af0d70b12a25ec09d4162d199e19ec1b00279b21a46e2690b3007c7113d64204ea26000cc72fe0002bf26826120f1050b405b1422d07883a60b00080af03778f0cf0b3007c7113d0005e15da25d0b41130080b12a20af03741625778f0cf25c01625f2945bd10096f2b67c00e75661a42610d22650d32690745c51025dd1320b503b97713898f1695c90245ce0225e00207c80917e008797b05298002f99202c56e0e258606710400f05a00c10705326705926306305d00b0590937cc01a777034c1b00205f09e73405b72106c71c0b971416310b05646e26926b0150b3007c7113d63600e63306062401061f01861b08361304610900da26000cc72fe00057351d2bf2090f20080b105c0af02d78a25677d07a0b3007c7113d0005dc5cf2650b40d33a577319c0b00080af02d77d1170b3007c7113d0005cf5c42610b40d20080af0370b11dd78f0d076c25525e01625d2955bb0e096d23d7be0812610b52650cc2690745c31375db1b25bf1dc0b503b97513698d1b19712545c90245ce0225e00207c60a17de11c7c215a97b05298002f99202c5640fc56c0c75840ec56825310400f05a00c10705326705926306305d00b0590937cc01a777034c1b00205f09e7320df7210c471a0de71619871208210b05646e26926b0150b3007c7113d63600e6310b162401061f01861908b6150b061101910900da26000cc72fe00057351d2bf2070813a47892d00b00080af02d77d07a0b3007c7113d0005da5cf2650b40cc3a37711f90b00080af02d77d1170b3007c7113d0005cf5c22610b40b52cc21000320705820f16820b12c2091b072709f74f0a65780125a015d7d20327fa15c10400f1070532130047cc01ac1b00220d2887212cf57207310b05664c06962401061f01810900da26000cc72fe00051d2bf05f09e072868220369005bc525050c0f200916721000321300420f06d20b0c320906c2070c4c1b00220d28872004a0005722bf05f073072868220369005bc525000916721000320f06d20906c20715920b25272004a71819773425120d28805e05d0590755780127d227641601e41324440f2cb50c07341524e58a0179251229470867e408d0ae0089930200b10a94111e45e129940d1e340b1e27980ab77e16b2620160b50572670342690f95d10a55830c25c902457301a5eb0b856b03c5870875670e756508198324c7dd12f97b0767cd05399d1997c50dc7e10f67c112e7bf08f10600f1050cc2650b525d09e213004c1b00226108e25f08010b05646e26941901d26b0150b3007c7113d64104c63600e63306062f03062704f61f01861701f61304661101910900da26000cc72fe00077751d2bf034072868220369005bc525000916721000320f06d20b0c320906c2070c472004a20d28805e00c05b07d5750337cf1f397c07f5ca1575770da7d11a897e0d45cc15077824d5931af57b0927ed2ce7d50e599a2cd9820a557301a5e80ac5d00a97cd0520b000897a0240af0375c82997961f878f14d77e16b77a24f2620162690740590753c102321300405d00b,
0x10da26306326907426705925d09e77703410b05646e26926b015c7113d63600e62401010900da26000cc72fe00051d2bf0b40af0da2d68ce1343be0283bb1a23b51df72006e20c0032070827131d83b72923bd07c3b911a20f0a720b0648d407b72608405800c05b07d5770da2090e75780127d20f221128a05f0733c102321300405d00b57b0925750335931af573081c1b0027d514f7d10d97cf0b67ed1b563f10962704f62305062103ea26000cc72fe00051d2bf1070b40af0da1e141401e4131d640f2da26401626121a94815479a0d75ec09d99e11b7f109c59725d8f31295411425113ac8c33ab52129f5132ab5670e78d321c8c52257c112e7241947163aa71416341706241109a40d0b240b09925f29493c03f5e002051925c5220a299208d3be0287e50173bd07c3b911a8cb25b58b0758d407b05800c3bb22105b0673b72925770da56f09158708756915a5bd1003b51de3c102305d00b57801226306305f04a20f2d920b1b32690747d10d97c919a7e10f67c319596f10fc1b0027d20f226705925d09e57308177703473405b72106c71c0b971b2d846e26941901d26b015c7113d64204e63600e63306062305061b0836150b0613046a26000cc72fe00051d2bf2091070b40af0e70fa1b001135e00a1b727e3650d53631f61b525a1b306536704b36110b87d1a08752596c709b6df07088d04400400650d2201b91810091428690723690051bb001bc502e0073a953116f8e32d773405b20800320d06e2070820031437212d67131d805800c3b729221128a58708705b0bf21300405d00b05f0737e10f68ce134c1b002573081633060a26000cc72fe00058a54152352051d5185125103bf2bf20e20a1071422801b10ad6ee12700058a5415233bf2bf21020e20a1070590031432c01b40111b92c91b32266be3a86ef2c81b703d6cb2081b118e6d111900054152351d5101ba00914200320d09820908c20709773806158a01720f16e20b0bd7e408d05800c25e01699302041705121128a05b07d2612a05e129c26529b92a03605f0732630633c102321300457b0925770da5cb07f5750335c90245931af5c107e5bd1005bb0e05d90db05d2d55ce02225d09e573081777034c1b0022690747d514f7d10d997d0b37cf0b697b0767ed1b59730c996f10f96d0ee98b0ef26720f5790af9800d646e26926b015c7113d63f10963600e62f03062704f62401062305062103e61f01861701f613046611019a26000cc72fe0007d251d2bf1070b40af0f205192a0364161395ce02220e0039800d620b0e320d09820908c2070977d30127440f873806157907505800c05b07d59609c58a01757b0925770da5750335931af7f011b7e408d7d514f7d10d97cf0b67ed1b510600f10502c99f09d9930205ed0d75e10370ae0080b109e21128a05f0733c102321300405d00b269074573081c1b00279b15578f0cf10b05646e2690b3007c7113d64204e63f10963600e62704f62401062305062103e10900da26000cc72fe00051d2bf25d0b409e0032070de20925720f13920b1b471b0c74172a220d1cf05a00c0590752690bc56d0a157801258a0177c71367d20327e402110400f1070ee21128a97413796c0e005f07321300405d00b5c21f95ba0a0573081c1b00278f0cf7702587680dd10b05646e26963600e62401061908b61101910900da26000cc72fe00051d2bf25d0b109e0080af0370b11f978f0cf77025825c1435c31379751367c60a156c0c771a1b320a00320f1422090f220708120d1cf05a00c21128a05f09e0b503b0590755c902457801258a0175e002097b0527d20327e402199202c10400f21300405d00b107053777034c1b0027cc01a10b05646e2690b3007c7113d63600e62401061f01861908b10900da26000cc72fe00057351d2bf08101626507a25f0d077c02d78e0370ae0080b11432612a05c107e9731647c403c56a08571805a20a00320d1cf26907405a00c0b503b0590755c90245ce02257801258a0175e002097b05298002f7d20327e402199202c10400f10705326705926306321300405d00b21128a7cc01a777034c1b00205f09e20f1422090f220708110b05646e26926b0150b3007c7113d63600e62401061f01861701f10900da26,
0x177c02d26b015c7113d0005e15cf2682662640af0370ae5d90da5150d141601e4150430b508140b04240d04140f04041104941304841901dc7113d0003ba2bf26710505e0ae3b49343b35830c20ae0087dd23f0b50810b109e98a0db46e2690b3007c7113d62f030a26000cc72fe0005d94172bf1050da3b25c107e9731647c403c91c13056a0d176e2ca0ae0080b109e41601e41504340b04240d04140f0404110494130480b508146e26941901d0b3007c7113d61701fa26000cc72fe0005153ba2bf26710505e0d10867980e15eb0b853e1ad99d1656ec11e9460ea7ee0b71b00115941081b311f1b50c57420ff2060032091141b703d20f1406cb06f3bf1fb20b05a0040061b91818c72de7190850090cd20d1cf00323205a00c0ae0081bb0010590750b109ebc502e5ce02257801258a0175e002041601e21128a21300405d00b00702a98002f7d20327e402199202c41504340b04240d04140f0404110494130480b5081c1b00251d03446e26941901d0b3007c7113d64104c63600e624010a26000cc72fe00056a5153ba2bf26710505e0d10b85ea08699d1659460ea7ee0b75941087420ff20600320b0ae3bd3b12091143bf2dd20f1a58df2dc7311a35832b59353b07863af52c3ae8883ad7980e153e12d89a16136600a36107935f0948900355340d16e31d23631b81b507736504d8711b76c316a87908800400600323278e0371b91810ae0080090cd20d1cf0b109e3690051bb00105a00c41601ebc502e05907541504321128a21300405d00b00702a5ce02257801258a0175e00200b5081c1b00251d03440b04240d04140f04041104941304898002f7d20327e402199202c46e26941901d0b3007c7113d64104c63600e624010a26000cc72fe0005d85143ba2bf26710505e0ae0283c10233b71253b51243b90be000c1a3be3bc3ba20b05e0ae07e9731645c00d87c403c91c13056a05d5652915672a158329305f07357328f05907557801258a0177d20327e4021c1b00246e26963600e62401061701fa26000cc72fe0004172bf1050b109e0ae7a512b54a17950d2200090cd05a00c05f07357301a7cd05297a0245c803b77717c26601686907226318425f18325d1822690bc2651462611a736900577d13505907578f0babc502e5ce02257801258a0175e00205f610405d00b00702a98002f7d20327e402199202c9a8103c1b00251d03446e26926b015c7113d64c06963600e62401061f018a26000cc72fe0002bf1050b508101625f18325d1822690bc2651462611a777d13578f0ba5ce02258a0175e002098002f7e402199202c10400f10707697a0245c803b0b408126705926306377703410b05646e26926b015c7113d63600e62401061f01810900da26000cc72fe00051d2bf0340162652562611d725f0fd78b05c76f19376b0fe5dd1325c107e5bd10098f2db9730c996f10f10600f1050810b00080af0da25d09e26705926306377703426907410b05646e26926b0150b3007c7113d63306061701f61304610900da26000cc72fe00051d2bf0b40810032090b920719871d0e271725356f09156915a7c91387c32549761029701dc5c419c5be1dd20b0bd7721e076c25525e0162610e72650f24172a220f1403bf1343bb12a8cf0bf20d1cf05a00c21128a05f07357308105907521300405d00b0b000826705926306357801258a017269074c1b0020af0da25d09e7770347d20327e402146e26926b0150b3007c7113d63600e62401061b0836150b0a26000cc72fe00051d2bf1050b40810283b51243b90be20a0032070df3bd25f3b725e20905b7330ec8e31b673506758511c5870877df1b17e116920d1cf98c1b298e13205a00c5da0cc5dc0d305907521128a20f1403c102321300405d00b5ce02257801258a017c1b00298002f7d20327e402146e26963600e6330606310b1624010a26000cc72fe0003be3ba2bf2651050b405e0f20032070de20b16d2090b971b0c771d0e256d0a156f0917c71367c91389741379761025c20b55c40d25ce02221300498002fc1b00220d1cf46e26962401061b08361908ba26000cc72fe0002bf26121020e1050b405b0e701626507a26111725f0d077c02d78e0375ce0225e002098002f99202c10400f107,
0x101061f0182c303910900da26000cc72fe00058a57856d2690b51513c57381ef8e61ba3be0283b51243b90be20a0032092d82072df53401b2bc03a2bf0817e402110400f10707697a0245c803b7770f957309372114d21128a3c102321300420f2e720d2e63bd2e53bb2e43b72e305f1b9c1b2e271a2e18c82e02b920e2b720d2b520c2bb2702b31492c111210b05646e26963600e61f0182c303910900da26000cc72fe00071d58a56d2690b50591512d920e00320d3c420b3c32093c22072df00074171d21221015000320f06d20b0c320906c2070c400072121221020c14d24120e00320b1ef73924020d0fb20912020705872709000058a57821221005b14400320f24120b1ef20d0fb20912020705873924072709021128a58b0bc57926105f1b92680162651462611a726318425f18325d18278f0ba2671fc77d1350b407d213004c1b01426b015c7113d000bc497a5f75f15ed5e85e15d75d05cf5cc5ca5c45c25c053d53552552151f51d4141b505b07d2ae57407d9272af57b2be57724677818d92d24777e2489291f477a1515731175932609251229451fe0ae0080b10ac41601e79617177605940b04240d04140f0404110494130482661422651442632993c10235c90242bf0342612a026907446e26941901d0b3007c7113d000c1a97a5e85e15d05cf5cc5ca5c45c25c053d52552151f51d4140b405b07d0080b10ac0af02d7961fd77d07a0b3007c7113d0005e85cf2650b414425825c01625f1e07711f977319c0b00080af03726907426b0150b3007c7113d0005e15cf5c45c22662642622600b41421e51b41d21b91810092751bb0016ee1276e2047000bc454153500313f2872671fc0005d85ca5c85744140b512e2222671fc25d3c125f3c00b40080af1540b123e4133bf40f3be94923a91623c5971e65640fc74521e7120820b3007c7113d0008f25ed5ba41741441040c40a26820705b12b05d5833bd56b3bc5673bb56529005907b578115000c1a98a98197296e96c8d457246d05e05d19b41603846d13b000c1a97a9245732be26811728336000a36522f89b2ac36706a88b3ba3630f38733b987f28635f0fa6ec11e6dc10d6c410c1b011452f02752509553f1705210e951906651705453d04553101c7df22b7d514f7ef14e7d10d97c919a7c722a7ed1b57e10f610600f0092751050213690051bb0017e501b10b05664104c63f10963600e6330606310b162704f62305061b08361908b10900da26000cc72fe000bc45342bd0031143b81b60111b51316e33b76eb3b61b30656df2c28903b51b91810092758980ed88c04b1bb0013660f2000bc453c5345305245205181b000311423588123636400a3630a435f0f03611416d21261b427f1b30f21b91810092753690051bb001000bc45245205183661b00030f21d587c0d536400a3631f68752c135f13f6ce19036108a0092753690051bb0016c60b4000bc45205183661b30030f201625d0da2610d02630cf41709e0b00080af0375ce0225e002026907498002f99202c0b508146e26926b0150b3007c7113d63600e624010a26000cc72fe0002bf26626425e21010505b0e72572080032070df7330ec58511c7df1b198c1b25da11320f13920b1b45e002026907421300499202c20d1cf0b5081c1b00246e26963600e6310b1a26000cc72fe0004162bf25d21010505b0da2547c215a9701dc5682535be1dd71619876c2552060032090b971d0e256f0917c913820f16e20b0bd9761022690742130045c419c20d1cf0b5081c1b0027721e046e26961b0836150b0a26000cc72fe0004162bf25f2101050b105b0d12d120e0032070de20b16d2090b971b0c771d0e256d0a156f0917c71367c91389741379761025c20b55c40d25ce02226907421300498002f20d1cf0b5081c1b00246e26962401061b08361908ba26000cc72fe0004162bf26121010505b0d00032070ff20924a20b12374310872d1057290e45950b757f15e57b0927ef1657d915f20f16c7d50e599c0b89860e62690742130049820a55ea0a35d410720d1cf0b5081c1b0025d00a97980ab78213a77e16b46e26964104c62b0c062704fa26000cc72fe0004162bf2632101050b105b0cf14d26201625f0d025d0cf26111778e037,
0x1a26000cc72fe0009a810500015c64c069a26000cc72fe0007fa10515c2bc6462bba26000cc72fe0009a210511b11b64204ea26000cc72fe00099e7f010704e19e64204ea26000cc72fe00099e10515a0f564204ea26000cc72fe0007f01050f519964104ca26000cc72fe00099d10704c14e64104ca26000cc72fe0007ef10714e16564104ca26000cc72fe00099d7ef1051573cb63f109a26000cc72fe00099b1071091b563f109a26000cc72fe0007ed1071562ce63f109a26000cc72fe00099b7ed10508d08d63600ea26000cc72fe0009927e410700e02c63600ea26000cc72fe00099210502c02163600ea26000cc72fe0007e41050212db633060a26000cc72fe00098f1070600f6633060a26000cc72fe0007e11070f6169633060a26000cc72fe00098f7e11051543ca6310b1a26000cc72fe00098d1070b122b6310b1a26000cc72fe0007df1071531b16310b1a26000cc72fe00098d7df1050ef0ef62f030a26000cc72fe00098b10703012f62f030a26000cc72fe0007dd10712f23f62f030a26000cc72fe00098b7dd10514f3c962c215a26000cc72fe0009881051491ea62b0c0a26000cc72fe0009871070c015f62b0c0a26000cc72fe0009877d910513824c62704fa26000cc72fe00098310704f14f62704fa26000cc72fe0007d51070e50e562704fa26000cc72fe0009837d51050d60d6624010a26000cc72fe0009807d210701002f624010a26000cc72fe00098010502f032624010a26000cc72fe0007d210503218f623050a26000cc72fe00097f1070500d9623050a26000cc72fe0007d11070d91a8623050a26000cc72fe00097f7d11050b30b362103ea26000cc72fe00097d10703e0b662103ea26000cc72fe0007cf1070b61f362103ea26000cc72fe00097d7cf10507607661f018a26000cc72fe00097b10701805361f018a26000cc72fe0007cd10705305261f018a26000cc72fe00097b7cd10505219a61b083a26000cc72fe0007c910708313861b083a26000cc72fe0009777c91051363c861908ba26000cc72fe00097510708b22a61908ba26000cc72fe0007c710710f13661908ba26000cc72fe0009757c71050c90c961701fa26000cc72fe00097310701f0dc61701fa26000cc72fe0007c51070dc16461701fa26000cc72fe0009737c51050ee1956150b0a26000cc72fe0007c31070b010f613046a26000cc72fe00096f1070460ee611019a26000cc72fe00096d10701908f611019a26000cc72fe0007bf10708f23d611019a26000cc72fe00096d7bf1051371d460f025a26000cc72fe0007bd10702510446e2690009a95f61042bd46e2690009a35f013209d46e26900099f5ec09d0b846e26900099c5eb0b82cd46e26900099a5e911202046e2690009935e002013246e26900098e5dd1021b246e26900098c5db1000db46e26900098a5d90db3c746e2690009895d60e60e646e2690009865d50e00a546e2690009825d10a502246e2690009815ce0220d446e26900097e5cd0d407f46e26900097c5cb07f02446e26900097a5c90243c646e26900097b5c807e10246e2690009765c503a13746e2690009745c303907e46e2690009725c101e10046e26900096e5bd01d0e046e26900096c5bb01601e41901dc7113d00041641441241040e40c40a01503a2b920e2b720d2b520c2bb2702b31492c111210b05646e2692c3039cc72fe0002be2bc00f01626b015c7113d00026826626426226025e25c00d00f10b05610900dcc72fe0001061040080080b3007c7113d0000b40b00ae0071bb78b1ff5dd1325872eb98f1698e32ea7e001c3b80285300443b52e988c04b36600a3650aa3610793630c189003589c10e35f0fa0040060091016ef0ad6cb1211b00116e31d21b311f1b92e81b71ac1b50c53bf2628d528b72605820600320f2e700313f3690051bb00100701351d05554002953401b522026bc50092bc03a7cd0522bf0817d20327e40217f00f510400f10707697a0245c803b7770f957309372114d20d2e63bd2e53bb2e43b72e320b16d2090b971d15171a2e18c82e005800c05b14421128a3c1023213004c1b2e205d2d505f1b92b920e2b720d2b520c2bb2702b31492c111210b05646e26964204e63600e633060624,
0x1007013bc50092bc00f2bf1487493ce5730937210c458b06173909771208200020705e05908f00d26707125f06878b05c2650cc25d1135dd1025db1002611a698f15498d0ef77f0a92632997e001c7de0275d10a55c902453004452e05e9830d697b05288c04b88a06a7d40957cc05536627e5240e851c06f50d2200040060b51460090f800313f26917486907205f04a5ce02252202653401b5e002054002954a173c1b0143690051bb00100701357309398002f7d20327e402199202c7f00f57fa15cbc50097210c46d21ae6ca03d0004172bd2102071b71050b105917606a36600a88b05e3630f352f02787314a7df0ef51705498c1007c70c95da11397403925c00d5c214226313a78310726707125f0682610d278b05c2650d35c503a5d50e05dd10297713698713898f1547c80663650aa35f0947d82497e001c51809b8900355281f55300706e31d236108a0040061b91810b51460090f800313f26917405f04a5ce02252202653401b5e002054002954a173c1b0143690051bb0010070135730931b511998002f7d20327e402199202c7f00f57fa15cbc50097210c46de0656d61a96c60b40004172bd2102071b31050b10591071fa91e2ec5c303956c22c9750c98c822d7c60545160780040060090f800313f52202653401b54002954a1733be0c51bb0010070137d20327e40217f00f57fa15cbc500971a0de6c41160004172bd2102071b51050b105911918e1b01ce6d111900054b5355231ba0090f80a41b401136200a1b727e1b110d1b306536110b36517236706a35f14b50d2206dd13c6df07088d04489909688b05e8690720040063690051bb0010070131b9181000bc453c53052e52c0080020b000d26313a25f0fd25d0dd78310776b0fe7690a00b00070af03692b0512612a026529b4160385ce02246d05d57907b9800108d50a27d30265230313be0c56d102b1b41d26e20475341140020060052042671755970f85131d974521e7c30b050f1bd7bf08f1b9181009147c1b0141bb00100701305f04a50d1bcbc500957309352f02751f1585170545c101e5d50e05bd01d5bb0165d90db2bc00f7210c42690747df1537cf0b67c710f97301f9870c096f04696d01998b0307bd0250002be2102071070b405908f23a94817554113f5341140020060052040091471bb00100701352f02751f1585170545131d950f1bd41601550d1bcbc50097df1537cf0b67c710f7c30b07bf08f7bd02540b04240d04140f0404110494130484150430005962bd2671070b41751d379a2b40b00070af02d5ce02298001077d05f7d30265230316d102b1b41d26e20475341140020061b91815ec09d00520400914799e04e52f02751f1585170545131d950f1bd50d1bc1bb0010070137f10297df1537cf0b67c710f7c30b07bf08f7bd025bc50090009485402bd2671070b41751d83b729220f2a820b2270007132bf05e05914800f2bd0552bf03451c17c26600d25d3cd2653cc2631e876822e26108e25f08077603b78a1bb7702005c90245dd1025c30395bb01697b0187cd05398f06097508b96d0191060081051460002680b514618426200d25f18325d1822671482651462611a753401b77d13578f0ba2bc00f5ce0225e00202bf08198002f7e402199202c0002681050b51460060091010050786cb1216c410c1b00111b92e81b311f1b71ac1b50c53bf2628d528b5170547c70c99740395c220077126356d15100313f1bb00157926100702a54002953401b522026bc500977d13551d0552bc00f5ce0227cd0522bf08198002f7d20327e40217f00f510400810701897a02458b0615c803b21128a05d00b7390977260587770f90b4074000c1a57226920705e05917418a10b0560006e32bf26620b0030561d010b056000c1a7685402bf26620b05916928d10b0560008e67387132bf05b165233cc72fe00046b2bf13d110c7113d000415269110043c7113d0004152670b4043048c7113d000413267048049c7113d000411267049040c7113d00040f267040041c7113d00040d267041042c7113d00040b2670421d6c7113d0004132650b41642dac7113d00040f2651631e4c7113d0004112630b415f1e3c7113d00040d2631031e2c7113d00040b26306910364c069,
0x108f7420ff7320df726058009025bc50090002bd20705e08b0e12660377990860ae0070b11e99301069460ea4160382bf0a17c73dc57e3db5173da8da3d95d50e09871387d82498732815281f55eb0b846d18b99d15798d0ef7ee1707de02753e12d52e05e89a16188a06a3661193be11f6c53d82650d30b51462691075dd1025ce0225e002098f15498002f99202c1040081070835941085780905840ec56c0c77e001c7c806605a00c53007051809b21128a05d00b004006c1b014007013009025bc500900308b05908f7420ff7320df72605871a0de6de0656d61a96c60b40002bd2071b305e11907126603778b0c60ae0070b10d891c1309380eb4160382bf0337cf3d751f3d656a2de87b3d546d3d46cd3d35741f27221da5c101e9730ee8c61fb7c41be5141b78701b82650d336200a0b51463650aa35f0942691078900355dd1025ce02253401b5e002098f15498002f7e402199202c1040081070835861b67e001c7c80668e216f53007051809b36108a3be11f6de0656c60b41b20111b727e57809005a00c50d2206e31d221128a05d00b8690720040061b9181c1b0143690051bb001007013009025bc500900308b1b10c41b50f805908f7260580003662bd20705e1191fd2640377971fe2670430ae00794426041407d0b10bb4160385e91125cd0d45cb07f92411746d13b5c902459226599b08d97f0b397d0765720bf97b0528ee2ef7ec0457d00e97ce1588ce1347cc0552bf03453c0965201a051e1d151c08889817287c0d587a14c87804d36400a0b514636708926910787e2ee5c101e5c30395c503a5d10a55ce0225220265d60e65e00205ec09d5f01325f61049730ee9750c99771369830d698002f7d203298814999202c99e15a9a211b9a80001040081070dc5780907d40957c80667c60547c41be3be0c505a00c5342ed5240e851809b51607851416a21128a05d00b0040063630a435f0f0361141c1b014369005007013009025bc500900308b05908f7260586e21316d21266d102b6c625a6c41166c20770002bd2071b505e0f812b41526492a0360ae0070b11fa91e2ec41109a40d0b240b09993c2c75c303997508b58a3d24160380b51462691075ce0225ec09d46d18b5bb0162bf0af98001099e04e98d0b196d0197d30261060085230311050f58e61ba5780905840ec56c0c76d102b8f31297f10293be0c505a00c1b41d254113f21128a05d00b1b9181534114c1b0141bb001009025bc500905908f7320df72605871a0de6e20fc0002bd20705e00308b0f854a17352202653401b7d20327e40217fa15c1040081070257bc1bc50c1471bb001bc50090002bd0090250f852202653401b54a1737d20327e40217fa15c1040081070257bc1bc50c1470080060050c41bb0010070130030fcbc50096e30ce0002bd2071b105e0c4114bc50095350470006e22bd0030fc05c0b000778a0680af03725e0e72670ae3bb06b8e61652be0c45bb01696d1375640fc7be1bd5dd10298f1547e001c53004488c04b2650cc36600a0b51463650aa3610793630c135f1eb26910789003589c10e46d18b5db1005ce02253401b5e002054002998d0ef98002f7e402199202c7f00f55780905840ec10400805a00c10710f21128a05d00b7de0277c6054c1b01436900552e13c51607850e11805908f7390977320df726058712082bc50096ef0ad6e30ce6dc10d6c410c6bc0ca0002bd2071b105e0050c413577c2610b40740005cf5792691073d176818c2660370ae0070b123e91623c2650cc0b5146416038000c1a5e15da5cf5ba56550f46c2be2680c405c5dd10278a06898f15425e00d7e001c2630ab26718c5300447990a32650cc2610b57690a025d29588c04b5eb0b85db1005c30395bb01636600a99d15798d0ef9750c996d1373630c17ee1707de0277c60547be1bd89c10e53e1ad52e13c51607850e1186ef0ad6ec11e6dc10d6c410c6bc0ca1b00111b31071b71763650aa36107935f0948900356e31d21b51190b00070af03f93d06241603846d3d00040061b91810090f800313f5ce02252202653401b5e002054002954a17398002f7d20327e402199202c7f00f59a211b7fa15c10400810708f0b514626917459b3cf21128ac1b0143690051bb001,
0x10eb4160382bf09158606756e0e246d05d73405b71c0b95731802080038cf20220b0c58d50a22612a02650cc3be0c45ce0229800105ec09d7d302699e04e5230317f10296d102b3660f254113f1b41d21b10ce5341146e20fc72114d0020b021300405d00b3bb06b52f0275250955db10052d0c85210e951d0555190665dd10253d0455c101e53101c5d50e01b9181c1b0141bb0018e608f7df1537d50e598d0b17dd12f7d10d97cd0537c908398f0607ed15697301f7e10f69870c096f04696d01998b0300b5146009025bc50092070580007222bd26821020e20c10705e05b0de12857808b8d50a25971e65230318f31296d102b54113f1b41d25341146e20fc0020b02bf03c1b91811bb00152f02752d0c853d04553101c56a085009025bc50097df1537dd12f7ed1567c50dc7e10f67450e372706471805a0003bf2bd20b1070b405b0c50070af0360b10d892b05191c1304160380b51462690975753e32bf0b757912856a08559420105a00c0593e28f02a98d13e17232c646d05d5731808d507c8cf2663bc0283b71253b90be72706471805a20a00372114d20f1403b50823c102321300405d00b5c101ec1b0147ef14e97301f96f04696d01998b0305ce022209162207058000bc49813be3ba36721020c1b510705e0c412e5cb07f5c90245d90db97d03e97b01898b0304151100b407400057426910709700d26313a25f1f025d15526705f78313379a0d777c02d0ae0070b10bb9301062612a02650cc9241174160380b514626910746d13b2bf01a57e2f55782f457204a05e1403bb2f372d2f27270a720e00372114d20d08f20b0973b50822091623bf1ba3bd3e03b93df5ce0229800105ec09d7d302699e04e5230317f10296d102b3660f254113f1b41d21b10ce5341146e20fc0020b021300452f0275250955db10052d0c85210e95c902451906653d0455c101e53101c5d50e01b9181c1b0141bb0017df1537d50e598d0b17dd12f7d10d997b0187cd0537c90837ed15697301f7e10f69870c0009025bc50092070580008e62bd21010708f2343ba0283b71253c10233b5082c1b014209162000bc43be3bc3b836721020b1b50971b92681460b408b5973de2bf28857909f05e1a23ba0283b72a67443dd3c1023c1b014bc50097260fb0003be3bc3b83b42bd20d10708f00d2630ab25f0fd25d0dd7990a376b0fe7690a00b00070af03692b0514160382612a02650cc46d1155ce0229800107d30265230316d102b1b41d26e20fc0020b01b9181c1b0141bb00152f0275db10052d0c85eb0b853d0455c101e53101c5bd01d5bb016009025bc50097df15398d0b17dd12f99d04c7ed15697301f7e10f696f04696d0192671752690740005965782be2bd1070b408b23020e00320d1df20b124213004207058000c1a3b52102080820c53bf1ba8e71913b42f01b41d25341146e20fc2112f10020b01b91811bb00152f02753f17052d0c853d04553101c009025bc50092bc00f2bf03c56a19705e0827df1537ef14e7dd12f7ed1567c50dc7e10f61060081050587420ff7191590002070582e936600a3630c189c10e6ef0ad1b00111b71ac3650aa36107935f0948900356e31d21b50c52112241b321f00400600313f3bf1ba1b9181c1b0143690051bb00100701354002953401b009025bc50092bc00f2bf01257909f7260588e71913b42f020b05a05e0827191597d20327e40217f00f500020710505809e4160d10b00070af03725e0e72650cc5db10098d0ef7de11c5840ec2670ae3bb06b8e61652690745ce0225e00200b508198002f99202c10400810710f7c60a156c0c705a00c21128a05d00bc1b0022be00f2bd08b05908f7390977320df71a0de71208200020705e0820e12660377990860ae0070b10bb9241175720bf8ce1349460ea41603846d18b2650cc5eb0b85db10099d15798d0ef7ee1707de02753e12d52e05e89a16188a06a36600a0b51463650aa2691078900355c90245ce02253401b5e002097b05298002f7e402199202c1040081070537cc0552bf03451c06f3610cb3630f135f1113be1ac6ca03d1b60116e31d21b50f800400600308b1b10c41b31195941085780905840ec05a00c21128a05d00b1b9181c1b0143690051bb001007013059,
0x101c009025bc500997b0187cd05399d04c98f06097301f7e10f60002bd10705d2f805800c5861ff05b09078a1bb5791070b40742680c48d50c57e42f605f3e672421d8cf0633b71925ec09d99e04e7f102954113f5341143b508220906c3b92037390987352f77260fb72006e20c05d3bb06b8e608f5ce0229800107d30265230316d102b1b41d26e20fc0020b03c102305d00b52f0275db10052d0c85cd0d45cb07f51d0555dd10253d04553101c1b9181c1b0141bb0017df15398d0b17dd12f97f05097d03e97b0187cd05398f0607ed15697301f7e10f696f04696d01998b030009025bc50090002bd21010705d0ab26200d7990a325f0fd25d0dd26705f5eb0b876b0fe7690a077c11d99d04c0b00071060080af03610503292b0517d30264160382bc00f46d1152bf01757907b58b06105800c05b0a85730c42612a02650cc05d00b5c101e5bd01d5bb0165ce0220b5146000c1a98a98197a97296e96c8d48ce7e57cc7387257215ed5da5cc5ca54052226805e0c40283bf0a23bd07c0008d55223c03ba3b83b63b40c51f025e00d25d2437990869460ea5941087422b926313a78313393010657e10572c2b805a00c0592b15eb0b85d50e020c05d99d04c9870c026705f10600877c02d1050320ae0077d30260b10bb4160382bc00f05d00b5c90240b514621128a92411746d13b2bf01a000c1a97a8ce7cc7255ed5cf5cc57352226826426005e0c42023be0283bd2660008cf51c3c03ba3b83b63b40632f272c2f520e00320b2527342515870eb57f1069390c693113378a0687821f025e00d25d15526306379a0d777712220912072709f57805126705f92a03677c02d0ae0070b10bb4160382612a02650cc92411746d13b2bf01a0b514657204a26908b05e05d72114d5ce0229800105ec09d7d302699e04e5230317f10296d102b54113f1b41d25341146e20fc2130040020b01b9181c1b0141bb00152f0275db10052d0c85c90245dd10253d0455c101e53101c5d50e0009025bc50097df15398d0b17dd12f97b0187cd05398f0607ed15697301f7e10f69870c02070580002bd21020c10705d1b90b407400026905f08b0283bf2023bd2663b93e58ce1805720f972114d77603b21300405d00b0b40743c13e43bb06b3b71923b51915c902451d055c1b01426805d8e608f97b0187cd053bc50090002bd21020c10705e05d00d25f16e26316c25d13920e0034170af20908c5e129c73806157503320b05658a0172be08b26717557907b59725d8d50a28f31293be0c43660f21b10ce05800c05b05d5250957d50e55210e97d10d92612a02650cc5ce0229800107d30265230316d102b7e42f654113f1b41d25341146e20fc21300405d00b0020b01b9181c1b0141bb0013bb06b52f0275db10052d0c85cb07f5c902451906653d0455c101e53101c5bd01d5bb0165d90db009025bc50098e608f7df15398d0b17dd12f97d03e7cf0b697b0187c90837ed15697301f7e10f696f04696d01998b0300b51462070580002bd26821020c10705e05d00d2630ab25f0fd25d0dd7990a376b0fe7690a00b00070af03692b0515790af2612a02650cc5ce0225db1005eb0b85c101e5bd01d5bb01698001026907498d0b199d04c97301f96f04696d01926720f0007d25e058b4172bf1070b40af2c57220de20800320f0df46d05d20b0c55731808d50a28cf2023be0c45ce0229800107d30265230316d102b3660f21b41d21b10ce6e20fc72114d0020b021300405d00b52f0275250955db10052d0c85210e951d05551906653d04553101c3bb06b1b9181c1b0141bb0010b51467df1537d50e598d0b17dd12f7d10d97cd0537c90837ed15697301f7e10f696f04696d01998b0308e608f009025bc50092070580002bd26821020c10705e05b05d00d2630ab25f0fd25d0dd7990a32612a076b0fe7690a05eb0b85c101e5bd01d5bb01699d04c97301f96f04696d01910600810503226705f7d302652326277c11d0b00070af03692b0514160382bc00f2bf0c25821a33be14005f2f43bb2f37301a55791282650cc0b51467270a7000c1a8d47dc5da5cf46c26820f05b0df00d26313a25f06825d15526705f78313378b0c679a0d777c02d0ae0070b11e993010657e10572c24a938,
0x100400600313f5ce02253401b5e002054002998002f7e402199202c7f00f51b91811040083690051bb00100702a0b514600902510705dbc500900051c2bd2682640b106309f26707178b05c5dd10298f1547e001c53007000400600313f53401b5400297e40217f00f510400800701300902510705dbc50096de0650002bd2682642621b30b109f2ee87f08936600a36114100400600313f52202653401b5400297d20327e40217f00f53630a410400835f0f036900500701300902510705dbc50096d102b0003642bd1b50b106a36600a88b05e3630f352f02787314a7df0ef51705498c1007c70c95da11397403925c00d5c21422610d23650aa35f0948900356e31d21b50776c33eb25f06878b05c5dd1025c503a98f1549771367e001c7c806653007051809b00400600313f5ce02253401b5e002054002998002f7e402199202c7f00f536108a1b91811040083690051bb0010070130b514600902510705dbc50096de0656c60b40002bd2682662642621b30b109f3ea8813e936200a36107935f0948900356e31d21b51263670ed3651726d30e889909600400600313f53d04552509553401b5400297ed08d7d50d67e40217f00f599a1129820a51b91811040083690051bb0010070135e80ac5d00a900902510705dbc50097961f877e16b0002bd2631b60b106317c77620926603726507a77c02d5ce0225e002098002f99202c0005c951c2681050af05f0a436200a1b401136110b1b306588d0446df07053101c7e115498e1025dc0d326405f57204a72109f1b110d36706a35f14b6dd13c88b05e52f0277df0ef98c1005da0631b703d36504d6cb06f87908800400600313f5ce02253401b54002998002f7e40217f00f52130041b9181104008c1b0143690051bb00100702a00902510705dbc50090b514651d05520d08f00097a7cc2bd26805f04a26721000320b0c320f06d20906c20705800072151c21220c09f0111b71ae1b30b41b110c6d30e86c709b6c50785250955190665170547d50d67c91367c70c99820a597603a9740395d00a95c40d25c20b577e1a626000d2631f826707125f0687970ac78b05c25d1135e91125dd1025db10099b08d98f15498d0ef7ec0457e001c7de02753c09653004452e05e8980ed88c04b88a06a36600a3650aa36107935f0948900356e31d21b50773631b86c316a8711b75151be7c50ee97201e5c00d891c13026507a77c11d0b00070af1bf92b0519531c041603846d11557909f56a1975a10a674e2f97260fb7191f700400600313f5ce02253401b5e00205400295f610498002f7e402199202c7f00f59a80001b9181104008c1b0143690051bb0010070130b514600902510705dbc50092bf2880002bd26820d05f08f0111b30b41b110c6c709b6c50785190665170547c91367c70c997603a9740395c40d25c20b526000d26707125f06878b05c5dd10298f1547e001c53004488c04b36600a36107935f0948900356e31d21b50773631b86c316a8711b75151be7c50ee97201e5c00d80b00070af1bf91c1309531c041603846d1155a10a657909f56a19774e2f97260fb7191f720c00321126720f06d20b0c320906c1b703d36504d2bf07372004a6cb06f87908857305f0040062650cc00313f26329925d1135ce02253401b5e00205400295f610498002f7e402199202c7f00f59a80002130041b9181104008c1b0143690051bb00100702a00902510705dbc50090b51465c902451d05520705800097a7cc5da2bd26805f0630032111ab20f16820b12c2091b074f0a65a01c09521bf0ae0070b10bb20d06e7212cf41603846d13b92411754a1795f610450d2209a8000213004869072104008c1b0143690055c90240b514600902510705dbc50092bf01a20705800097a7cc5732bd26826405f05f24325c00d26705f25f06878b0c69380eb5862512630ab7990869460ea5943e877c02d2612a02650cc5ce0229800107d30265230316d102b1b41d26e20fc7353e77432f153f1700020b052d0c80ae0070b10bb41603892411746d13b2bf01a0b514657204a26908b72126705e28a21005d52f0277df1535db10098d0b17ef14e7dd12f53d0457ed1561b9181c1b0141bb0015c902451d0555eb0b85dd1025c101e531,
0x10b00070af0375ce0225e00200b514698002f99202c0005dc5d026826626426225c10506d25f3bc0283b725e3bb1a23b920320c0033b508220b23120f10a20905b3bf16f7350678e31b605a00c0590755870eb58a0629390c693c03f0ae0070b10ac41601578a07179617140b04240d04140f04041104941304841504326600d26108e25f08025d1135e91125dd1025db10099b08d98f15498d0ef7ec0457e001c7de02753c09653004452e05e8980ed88c04b88a06a36600a36504d87907926509f2632998900350b51460040062691070030475c90245ce02253401b5e00206e31d297b05298002f7e402199202c21128a3c102321300405d00b1b50771b9181104008c1b0143690051bb0010070135780383630f13610cb35f1116c31c100902510705dbc50092070580007cd7772bd1b705e06c00d26707125f0682611a678b05c77f0a90b00070af03692b05141603825d11326509f2632990b514626906c46d1155dd1025db10098f15498d0ef7e001c7de02753004452e05e88c04b88a06a5d10a536600a9830d636504d7d40958790795240e88900350040060030475c90245ce02253401b5e00206e31d297b05298002f7e402199202c2bf0343630f13610cb35f111c1b0143690051bb0010070131b91c21b507710400800902551c1aabc50096d21ae6ca03d6c31c11070530007cd5782bd1b703806d20e00320906c20d2f720b2527200937342f805800c05b1445720f95861ff78a1bb5dd10298f1547e001c53004488c04b36600a36504d87907989003500400658b0bc57910700304778f0ba5ce02253401b5e002098002f7e402199202c21128a21300405d00b6e31d21040083630f13610cb35f111c1b0143690051bb0010070131b91c21b507777603b00902510705dbc50096ca03d6c31c10b407405f08b2070580005c82bd2691b706c0aa36400a3672823633f63613f535f3f400089187936807915071c3f37403f256e3f15923f07723ef7963ee5c503a9771367c806651809b6c60b45e911299b08d7ec04553c0968980ed36600a36108a1b20111b110c3630f335f21036504d1b703d1b511687314a8790886cb06f6c507800400600313f5400295170547c70c99740395c220077126305800c56d15105b14458b0bc78f0ba21128a5791070b407405f08b2680795ce02253401b5e002098002f7e402199202c7f00f521300405d00b1b9181104008c1b0143690051bb00100702a00902510705dbc500951d0550007cc3b82bd0291125e81fe99b08d7961717ec04553c0968980ed36600a3630c189c10e6ef0ad1b00111b313e9442605763ed5922658ee3ec8d22ad36107935f0942bf01a5720bf8ce12a3ba0283b508220905b3bf16f3bd25f3b725e8900357350678e31b66e31d205a00c1b50b10590751b703d36504d5870eb57805158a06221128a6cb06f8790889390c641601505f04a00400678a07140f04041304841504341109a40d0b240b09997b07e5dd10200313f92a03626603793c03f5c905f98f1545ce02253401b5e00205400290ae0077e001c98002f7e402199202c7f00f53c102305d00b0b10635300bb1b9181104008c1b0143690051bb00100701326509f51d05500902510705dbc50090b51460007cc3b82bd2680790c136200a89c10e35f0fa6ef0ad1b00111b50b11b306536704b36110b1b703d36504d6df07088d0446cb06f87908800400600313f53401b5400297e40217f00f51b91811040083690051bb00100902510705dbc500900702a00053051c2bd0bb0f11b601136200a1b50b136517289909653d0451b110d35f14b36704b36110b1b30657ed08d6dd13c88b05e88d0446df07099a11252f02753101c5e80ac7df0ef7e11540b000798c10098e1020040060af02d5da0cc5dc0d300313f5ce02253401b54002998002f7e40217f00f51b91811040083690051bb00100701300902510705dbc50097961fd77d07a0002bd2650b409f00d26707125f06878b05c5dd10298f1547e001c53004425d1132610b588c04b5db1005c303936600a98d0ef9750c93630c17de0277c605489c10e52e13c5160786ef0ad6dc10d6c410c1b00111b309f26306336107935f0948900356e31d21b50b11b703d36504d6cb06f879088,
0x10e725f06878b0092650d35ce0225e002098002f99202c1040081070130b514605a00c21128a3690051bb001bc502e05d00b00702ac1b00251d0342be00f2bd0000005dc26805e0580090095870eb41601541504326603741319d40f15b41109a40d0b240b09992a0362650d393c03f5ce0225e002098002f99202c9390c61040080ae0070b514605a00c1070130b105c05d00bc1b0022be00f2bd00000078b5dc26805e05800906e7210a820c00320b05a20f10a20905b71908573506757301a56b03c58708705a00c21128a7cd0537c50dc7e10f621300405d00bc1b0022be00f2bd00020705800010705e05801300a3631ed3611ec8851a152916078313393010636716135f1ee89b12d53f0e17990865eb0b899d1575d50e036504d9460ea7ee0b79871388790885942017d815e0040064160158f01db57e10500323240f0404150433ba0ae0090cd41109a40b09972c23926603793c03f20a0035ce0225e002020d1cf98002f99202c1040081070537cc01a57200920f10a20905b0b514673506721128a369005bc502e21300400702ac1b00251d0342be00f2bd00020705800078b58641240c2682640af05e05b00909e0b00074160bd0af03725e0e72670ae3bb12a8cf0bf5ce0225e002098002f99202c1040081070dc7c403c56a08571805a20a00320f10a20905b20d06e7350670b514621128a7210a8213004c1b0022be00f2bd00020705800078b58657226826405e05b00905b20800373506720b0be05a00c05f04a05907557805197b07e5870eb9390c65dd10298f1547e001c21122320f24b20d20358a06241601540f04041304841504378a07141109a40d0b240b09992a03626603793c03f5c905f0ae0070b10635300bb21300405d00bc1b01451d055bc50095ce0225e002098002f99202c10400810705d26509f3b80290b51462690137cd0002070580002bd0002eb05800c05b0905861ff7261205791078e32ea78a1bb20800320b0be05f08b5dd10298f1545ce0227e001c21122320f24b20d20321300405d00b98002f5300bbc1b01410400851d055bc500910705d3b80297cd0000b40742070580002bd2690132007712635c30399750c97c605456d15151607858b0bc6c411678f0ba0040060030315220260070130090256d102b1b401b5791072681460b40005ce0225e002098002f7d203299202c104008bc50091070530007cd2bd00008f20c0032111ab20f16820b12c2091b074f0a605e00c05b07d5a01c05cd0d497f0b35cb07f97d0769521bf7d00e97ce15805907557805158a06292a03693c03f0ae0070b10ac41601579617140b04240d04140f0404110494130484150432661425201a051e1d15d10a59830d67d40955c503a9771367c80665c101e9730ee7c41be5d60e65f01325f61045e911299b08d7ec04587c0d587a14c5240e851809b51416a2610b59881495ec09d99e15a9a211b9a80005342ed53c0968981723640b16d21266c625a6c20772632995c902497b05251c1aa5c30399750c97c605451607800400600303154a1795ce0225220265e002050d22098002f7d203299202c21300405d00b8690721040086e21316d102b6c4116c1b01436900500701300902510705d1b401bbc500926509f2690742070580007cd2bd0b40000111b31661b11216ca3f787907989003500400600304753401b1b70276e31d27e40211b91811040083690051bb00100701300902510705d51c1aabc50090007cd2bd1b401b0032111ab20f16820b12c2091b074f0a620d08f05e06c7760595a01c09521bf0ae0070b10ac41601579617140b04240d04140f04041104941304841504326606d25d1135db10098d0ef7de02752e05e88a06a26329926509f0b51462691075780385e91125dd10299b08d98f1547ec0457e001c53c0965300448980ed88c04b36600a3630f13610cb35f1115d10a59830d67d40955240e86d21ae36504d87907989003500400600304754a1795c90245ce02253401b5e00205f610450d22097b05298002f7e402199202c9a80002130048690726e31d2104008c1b0143690051bb0010070131b91c21b507700902510705d51c1aabc50096ca03d6c31c12070580007cd2bd1b70271a677f0a926000d25f06878b05c,
0x100d25f16e26316c25d1394170af5e129c26720f2612a026529b20e0030b514620b05a2690977192fc5cb07f5750335c90245c101e56b03c5bd01d5bb0165d90db5ce02297d03e7cf0b697b01897301f7c50dc96f04696d01998b03098001010600820d09820908c7d301221128a10500c7380615790758c61fb213004c1b0022be00f2bd00020705800058b52f52b5153bf05e0590260b971d25b8ca25c3be0283bb2213b51de20800320d2fb41706226000d93c03f25f29426329925d2955e00200ae0075c902456f0915bd01d5bb0163b729299200e0b101397b0187c908396f04696d0193bd07c3b911a20f0a720b0647e50171060088d407b72608458b07510500c0b514605800921128a3c102321300405d00bc1b0022be00f2bd00020705800057951951526826626405e0250205e103f99200e93d0627e501758b0755780127d220f10600841601510500c0ae00740b04240d04140f040411049413048415043c1b0022be00f2bd00000050c2670b40b00590210a436200a35f0f0369005bc502e00702a51d0342be00f2bd0000003663643601b500801c10d1b00111b50a436200a35f14b6dd13c88b05e1b703d36504d1b91816cb06f8790883690051bb001bc502e00702a51d0342be00f2bd00000052e3663601b200800501400a3630a435f0f01b40111b10ca6bd11850f18c36110b1b30653670ed1b703d36504d88d0446df0708990966cb06f8790880040061b918100901b53107100321453d17126600d2611d725f0fd25d0dd78b05c7970ac76f1932651f12630ab7990a376b0fe7690a05e91125eb0b85dd1025c101e5bd01d5bb01699b10999d04c98f06097301f96f04696d0193690051bb001bc502e00702a51d0342be00f2bd0000002681070b10130327d301257907558a0177e4021c1b0022be00f2bd00000010505900c00d26704826516441201541124240d2d440b2d392d19f9212d291f1fa40f21b5d10a59830d65c503a5c303991d0d87d40929771369750c95c101e9730ee57a0e47c809156e0e27c60a156c0c77c403c56a08572812371c16d71a1b371805a20a00320f10a20905b7350672610d025d0da25f0d15870877e11542630cf41709e20d1cf98e1025dc0090b00070af01405a00c10400810701341501c0b514621128a21300405d00bc1b0022be00f2bd00020705800026805e0580093fe8843fd6d61a936400a36108a1b227f3670893630c135f1eb1b10ad1b513187e0f489c23b6ee1276e30560020b052f2aa5292fa9311e98e13fc53d2ef52d2dd1b918100901b53116f5401293be0283bb1db5d50e098713858511c8ef2658df2dc8f12017d815e7df0ef5931af5830c25950b78f21e657e10598c1007ed08d52226492a11d7dd14f3bd07c8d41287ef1573b90be3b71257450e372c2395da0cc99a1125e80ac7961fd77d07a8e31b698a0db5d829b5ce02298002f59609c7f00f572706499c0b820a0033b50825ea0a320f10a20905b7981f173506726400d5870875780122610d025d0da25f0d17e11547d20322630cf41709e26704398e10220d1cf1040080b00070b51465dc00921128a05a00c1070130af014369005bc502e3c102321300405d00b00702ac1b00251d0342be00f2bd00020705800041526805e05801c3fb6de3fa1b60111b91c21b52681b31661b11216ca1011bb001bc502e00702a51d0342be00f2bd00000053000901b04341401526600d41109a40d0b240b09926329993c03f5e002099202c25d0da25f0bd4170145c905f26507a77c02d2612a05c101e9730ee7c403c56a08571805a20a00320f10a20905b41319d40f15b73506792a0365870875ce0227e115498002f98e10220d1cf1040080b51465dc00921128a05a00c10701321300405d00bc1b00251d0342be00f2bd0002070580002680af05e0580143f99393f85870877e11540ae00798e1020b109e2be00f2bd0000005dd4171050b40140a436200a1b401135f1ee1b111e89b12d6ed1ad53f0e17990869460ea36704b36110b1b30651b703d36504d88d0446df0706cb06f8790880040060032325eb0b899d1577ee0b75942018f01db3ba0ae1b91810090cd0ae0070b109e41601553107140b04240d04140f040411049413048415043266,
0x10335c90245c101e2670115bd01d5bb0165d90db97d03e7cf0b697b01897301f0b101396f04696d01998b03010600810500c0b514605800921128a213004c1b0022be00f2bd0002070580003bf26805e01404e7f109c99f09d59725d5ed2858f31295350476e31d21b502b5411436d00315220a220b06420f0a78d407b7260845780127d20109810225cf29c5e00205cd0d45cb07f5750335c90245c101e5bd01d5bb0165d90db99200e97f05097d03e7cf0b697b01897301f96f04696d01998b0301060081b918110500c0092757e50171bb001bc502e00702a51d0342be00f2bd00000058a3bf2662100b405900301401541706240b04240d04140f04041104941304841504393c03f5e002099200e7e501758b0755780127d220f10600810500c0ae007c1b0022be00f2bd0000002670b40b00590111ed36200a3611ec36716136522f35f1ee8851a189b12d0040060091016cb0111b92b01b72313bf02153f2fd53d4045292fa9470869451fe9311338cb25b8c922c8c72fc41401541115f40d10340b0697980ab7961f878213a71c16d71a1b371805a5d50e05e91125eb0b856f09156d0a156b03c41319d40f15b26200d25f0bd25d1b420a00320f01c9870c099b10999d04c7c90837c710f7c50dc4170af2612a05e129c92a03626529b5ce0229800103bb06b20d09820908c7d30128e60f773806157907558a00b5300145cb07f5750335c90245c101e0ae0075bd01d5bb0165d90db97d03e7cf0b697b01897301f0b101396f04696d01998b03010600810500c0b514605800921128a369005bc502e21300400702ac1b00251d0342be00f2bd00020705800026826605e0020060111b52681b31661b11211bb001bc502e00702a51d0342be00f2bd0000006cb1b81b60111c11b60111b91c26c24031b52681b31661b11216ca1010080060050215151fb51722d51925c1bb001bc502e00702a51d0342be00f2bd0000008ca8c88c653c3bf0020210ed36600a3651723614023630f335f21089909687525987314a369005bc502e00702a51d0342be00f2bd00000053c51851651400502100d26316c25f16e25d1394170af58a00b5e129c2612a026529b26720f0b51462690975ce0225cb07f5750335c90245c101e5bd01d5bb0165d90db98001097d03e7cf0b697b01897301f96f04696d01998b0307d301210600857908410500c7270a7c1b0022be00f2bd0000005313ba20f05e05901c4019390c641401541316440f16378a2565dd10226400d2612fb41109a40d0b240b09925f29425d29526329998f06020c00320900b3b72923bd07c3b911a20f0a720b0648d407b7260845780127d20109810224170625cf29c93c03f5e00200ae0075cb07f5750335c90245c101e5bd01d5bb0165d90db99200e0b101397d03e7cf0b697b01897301f96f04696d01998b03010600810500c0b514605800921128a7e5017213004c1b0022be00f2bd00020705800058a53126826605e00b2d75870878e216f7e10f63be0283bb2213b51de73405b10600810500c3c102305d00bc1b0022be00f2bd0000005313bc3b83b620905900b1f17990869462fd41401541316440f1632640255780127d201098102241706241109a40d0b240b0995cf29c93c03f5e002099200e7e501758b02654110e5141b789d0c15182598741f68701b853e1ad52a40050e11836200a35f0fa6ec11e6d83ff6bc0ca6ef0ad1b00111b501c52e0141b703d36504d36704b36110b1b30656cb06f87908826702188d0446df0700ae0075cb07f5750335c90245eb0b85c101e5bd01d5bb0165d90db0b101397d03e7cf0b697b01899d04c97301f96f04696d01998b03010600810500c00400650d2201b91810580090b514600901b8690723690051bb001bc502e00702a51d0342be00f2bd00000053026805e0020141e826200d76816925f0bd25d1b420a00320f1403bf0264170af2612a026529b0b51462690975e129c5cb07f5750335c90245c101e5bd01d5bb0165d90db5ce02297d03e7cf0b697b01897301f96f04696d01998b0309800101060083bb06b20d09820908c7d301221128a10500c8e60f7738061579075213004c1b0022be00f2bd00020705800058b54052f52b51550f2660af05e059026,
0x10245c803b97b0187770571060082671fc1050814151100b407426800105f0022be00f2bd00000000017950d22054b1ab00916721000320f16820b12c2091b074f0a65a015d7fa15c1040081070537cc01a57207320d288869072369005bc502e21300400702ac1b00251d0342be00f2bd00020705800005f0020283bb1a23b72923bd07c3b911a20c00320f0a73b50828d407b7260842091625780121b41d220b0567d20101b91816e204798102200901b53429a5cf29c00200653100b4141e793c03f5d90db5cb07f5750335c101e2670110ae0075bd01d5bb0165e002098b03097d03e7cf0b697301f0b101396f04696d01999200e5c902497b01810600810500c7e50173bf01405800958b00a21128a0b51461bb001bc502e3c102321300400702ac1b00246b13d51d0342be00f2bd00020705800026805e00129d36400a87429e36108a5180f21b214535f1eb1b10ad52523752140589c23b6ee12792d2479291f454016977e16b77a24f7691e826200d3670893631521b513125f0bd25d1b487e0f46e305620a00320f1405222645d10a55cd0d43bb06b20d09820908c2612a092a03626529b00927598304f97f0504170af8e60f77380615e129c5ce0229800107d30125790750020064141e75d90db5cb07f5750335c90245c101e2670110ae0075bd01d5bb01698b03097d03e7cf0b697b01897301f0b101396f04696d01910600810500c0b51463bf01405800921128a3690051bb001bc502e21300400702ac1b00246b13d51d0342be00f2bd00020705800058b26805e00a16c26200d25f16e25d13920e00320b0566e20475342984170af2612a05e129c26529b5ce02298001020d09820908c7d30128e60f773806157907558a0140020065cb07f575]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4243621888 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4243621888) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4243621888 12 c_Sw_m5s4_4243621888 (by decide +kernel)

theorem lb_m5s4_4243621888 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4243621888 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4243621888 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4243621888

def f_m5s4_4293953536 (x : Fin 5 → Bool) : Bool := (4293953536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4293953536 : List ℕ := [0x193400c5afa0000060c2a258330000000000000000000000384001c80000000000000000000000152bb89b00251000000000000000b539700000000000000000000001fe002e1db800e4c00000000000000000000a40025e00000000000000000000000f4000000000000000000000000000000002410000000000000000014100148044000f24cd0e4bd082d000000015d000b700000000000000000000810376346900027000260940000000b4c00003230000093c0000000000000037b0024300000000000000000000001190012500000000000000000000000d7bb4680000000000000000000061c34535c0000000024e00000000000036dbb09c00000000000000000000b480000000000000000087800000007f0554300000000158000021000000b7421b7853c44000000000000001b7000fd4d1b5d9d1ad5b66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df0000000000000000000000000000000000000000000000000000000000000000054400001db2311d000000000000000000000000000000000000000000000000000000000000000000000000000000000018c34ece108003494c00000000a13350fe540085e12000000039e003820000000000000000019500133003a10036900000000000000000000000000000000000001bc002cc000000000000000000005d5da000000000000000000004be8b0000000000000000000076563000000034e0010013c3b414b824904000000016e00000734000000000000000634222b1ee2ae599d0000000000b1400591b30031a0000000000000000000000000000000039d00000003a26ec00000000019700000001e0000d600000002464f4000010e0000000000001960000000000d44000000000000b1c00002719cc000020e0030db180000000000000039f72cdf3f0fb4f0cb3293b0030a0021868d59689a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000255000ed8671700000000000000000000000000000000000000000000000000000000000000000000002ec00214ba0030800050000000e0a00000000000000000000000000003040000000000000000032e0000000000000000000000236000000000000000002853d4000000000000001300028c00000000000000000000003219704a8d49d451bd0000000000000002b4000000000000093350003a00000d3f2200000000000000000000003770000000000000000028457c0000000000000019f001b800000000000011f000000000000000000000037000000000000000000000000000000000000001320000099e4a926486bd9b0018f8098980600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a9935292b0000000000000000000000000000000000000000000000000082682c654500091001ae27f18000000000098000000000000000221000000000000000000000038600000000000000097c0000000000000000000000e8f2500000001430c8b40e518000000000046c00000001b40000093003877d26d003890000000324003780000000238724000028300191000ab00000000a7003390000000000002200000000000ae0000000000000002b600149339034090179c6203c1d0603001c0d0301a02005,
0x1ccc00000000000000000000e70000000000000003e2a6a8ea0002450033e000000000000000000000023f0000000000000000000000000000acbd6f1000000000000000000000017f53d0d0000000000002a500000001a9bd2f0000000000000000a88000000000000000000000000000000000018a8294e0000000000000000029f00117b7205000000000000000000000000060000daad9b62d7b5ad5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec000000000000000000000000000000000000000000000000000000000000378009f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1260009f4003ac003a8e9000755527b000000000073c000000000000000000000000000003016636f001d000000002720039800000000000000000000000008c400e0e6c0000000000000000028800000000000000000346000000000000000000000000000000000000000000000000f1178004c48b0000000000001240038b0000000000000000005154d22000005a400000000023200174000000000000000000000037d000000000000000003200028700000000000000000214a3776000000016a0000000123001d300000000000000000000000000000000000000000000000000000000000000000002fb0000000000000000000000394e21d5002c4b0ec2b06c0003129ea298a22789a2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfc0000252cac0000000000000000000000000000000000000000000000000000000000000000000e0400e6c0000000000b1c2474000003612c0000000000000000000000380003030000000000000000032f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003101d84400066000000031d000002c0006c0000007acc40016400000bc00000000000000000000000000000000000000000036b000000030f000000027f0000000213000000031c00000000000000000374000000000000000000000000000000000000037500000000000000000000d2f4ad265ad2347002b4aceb2ac6b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40000000000266000000000000263000000000000192000000000000000000000000000391000000000000000990000000000000000000000000000000000000000041000b5002cb000006c80000000000001380000000002ca7d800000000000000000de800000000034000000002c90014200000000000000000000002c8000003fc00000000000000000000000000000000001827c9ef7b1e9001ff001810f59412c00000000000000000000000000030400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef04c003b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fd002e306c0012400,
0x18361aa6b003c065288004fc000000000000a280000000bd800002fe730b29dc0000000000000039900000000000000000230002cd0038fdb000000000028631000000000000000000000f3d14000000000000000002e40000000302ea0021d000a90005f0a400000000031e9ad2700000bac00002ff228581f39a518006d0000031f001ce002bc0000000000df800000000000000000001ba5a00000000be4000000059c979e0000020b00000000e55da470013abe00000000001ab0000000000000000000000000002be8300000000bf70c00000af6df3bc00001736a800aec8f1180000000001606c67900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000257000005bc00cc0000005c000000000000000000000000000000000000000000000000000000000000000000000000000a240000000000aec1b05003071cc1c5680000000000000000000000000000000000000857020000000000000000032dcb000000008d00000000000000000000000000000000028c00000000000000000000c2000000000000000000000000000000368000012a00000c385b1500000000001287095e000000039c00332100206e400000008cc00000000000000000000000000000379000000000000000000005961c00000000000000067912dcc0000000000000031b4780000000000000000000000dc8000000000000000000000000000003a000000000f2dc400000000ae9b96c00000000038d6b400340002400041c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094000000000000000000000000000000000000000000000000000000000000000000028080c000000000000e38953f9ac96000994b60000000000000000000000261000000000000000b9400888000000000000000000000000000e140000000000000039200000000000000000262000000000000000000000000000000000000000090000000002cdf7000bf000000008815c00000000032871a240000062c006400020c8258800002b97580000329e280000350000000000000327df0000000000000000005af3f00000002810000081c81cec0000137000f7000006fc000033a00000000008200088c00002b700000000000000000000ad40000000000000000000000134007e00000000321a0002e44e40042c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f40000000000000000000000000000000000000000000000000000000000000000000000000000000000002f32bc002a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020620000428000000079000a92a1000705406e00000000009c000000000035900000000000000000000000000015c83ef200000002ac0000000000003580000000000000000000000000002e08f800b8800000000000000000003570000000000000000000000000002690000000000000000000000000001260000000000000000000000000002db2100042400002ab002a7000000016d00259000000000000000000000007151cd1,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003349533700000000000000000000000000000000000000000000000000000000000000000001d494f3800000000000000000000000000000000000000000000000000000000000000000001218b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000510004f9b6501ca000000fc00000a50000000000cab4dd30000000000000000000000000000000007d57e4e0faab74100000000000000000000000002a0a6abaaf795e3789e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e1e85e97b5f17d5e4cc6a1a7695a469a2fd97648ba2dc57149be6e000000000000363000000000000000000d98595756113445669592038d552f52d3919a5c000664004419c000000000000000611f37c5ee7aeda7c1ed7a8c31fc6c470c7586a8aa46007eaa048000003e1af135c694314167981702c00002951842f06400002960380201800002970540400c000007d0040008c0000000001c40000000000000000000000000000000000000000000008dc000000000000000000000000000000000000000000000000c4000000000000000000000000000000000000000000000000000000000000000000005000000000000000010a700000000000004b80000000000000b80000000000007e400000000000041800000000025d0000000000000009a0000000000000000e60000000000002930240000000a48001680000000000000280000000000001f80000000a45be00000000000000021c0000000000000d80000000000000d40000298a404c000000000000186000000028f0780000000a38280029d0029e3240000362000000008d1e400000000000000000001c500000000000000000000000000000000000000000000000000000000000000239000000000000000000000000000000000000000000000002e90000037400000002791500000000000000000000000000000000000000000000000000000000000000000001fa00000458000000011c640008ea64001c8891bc0000000000000036171f6000000002e8000003e4778440000000b4400000000035f000007ec000035e000000023a000000000000000cdb5d000000000000000d1000d7000000000000000172002420000008800000e1000000006a19c0000000001c33716c000000002c00000218783540000000b4000000c694326000000000000000cf73c9100000000000000035b3823c00000002e70000056c9a558000000033c00001364a63b00000002e6000004d4990000000000b3c000000087c000000000048000005dcd4bf0000000063800000db14b5a000003880000000ae988afdc13d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000e877800000000000000000000000000000000000000000000000bdc00c2c00000002f845000000000000000000000000000000000000000000000000000000000000000000000052c0086dd26140017443,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c7638cd52740000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7773529d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000777539d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d57680000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4293953536 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4293953536

def c_Sw_m5s4_4293953536 : List ℕ := [0x10473690141bb0030070020b514310a0a746e1e026b02e0b3018c710c464c02263601362f1f862c10562400861f07d61703461318561101da26000cc728d000bc45b93672c10c72cd78f1840b00190af08e7670fa0b3018c710c40005e05b92650b41e70190b10a80af08e77c10476713b0b3018c710c40005ce5b92630b41e62cc7842cb0b00190af08e7670ca0b3018c710c40005d65b92610b41e50190b10a80af08e77c0917670c90b3018c710c40005ce5b925f0b417d0190b10a80af08e77c10376713a0b3018c710c40005ce5b925d0b41771e7414061417177419060c710c400041241040e40c40a2690b413700c1b70cd1b51021b31011b11006ba1f70040040030c71b91830090f91bb00300700286918150c0fb000bc47673672c12670c70190af13e0b10a878d0cc77c0ff5330fd5221f66e00906d11421b800c1b10f91b71f41b517d1b313735f2ca3651f58792c93631418732c83610fe86f2c75cf1405de1827d30217e208d87f04010a0a70b513f46e1e00b3018c710c463500f624008a26000cc728d0003672c12671ba0090f90cc5330fd78c13e6e00905de1821b800c2c00171b71f41b517d1b31371b10f92bd13d0080040030c786918136601c36528f36328e3611e635f1e55102c650e2c551c2c42bf1805a017f00508f41606154b0fc51413c50c0fb4150cb26602f2691e28a61e43690141bb003007002bc51e14132c34112c240f2c140d2c040b2bf7a52be76a2bd7682bc7762bb9142ba2650fa26313b2610ca25f0c925d13a76e13976608e0ae0190b12b92b302c2bb0262b70252b50242b90557fb0c87d30217e208d7ce02b7be04710a00b10508c1071359a913897217e46e1e041906026b02e0b3018c710c464c02263500f62400862100961703461101d2c301610900aa26000cc728d0009535f65d95c95c15bd5bb5b90b41e22b86ca1f31b600c1b10f91b31371b517d0080040030c71bb0030070021b91f28691f1000bc451d50d36536236035e00428f00c1b50a61b10f91b31376c31360080040030c71bb0030070021b91f01b71ef8691ee000bc451550d36336035e00428e2b76bf2b61b200c1b10f90080040030c71bb0030070021b91ed1b71ec1b507e8691eb000bc451150d36135e0041e62b56bd2b40080041b000c0030c71bb0030070021b91ea1b71e91b506b1b30c68691e8000bc450f50d35f0041e52b336601c3652b23632b13612b035f2af0008a63681e406140d17c40f17b41117a4131794151e741717740b178419060c710c40009152690b41e217741606126802f41503d26706a41906026b02ec710c4000bc541241040e40c40a26426226025e25c0b41e11e64611e04631e14671e44651e24692ae46b2ad46d0a52c02acc710c44711e5cc728d00046e1e00172b302c2bb0262b70252b50242b90a47d30217ce02b10a00b1070f898c2ab1050699812aa4681e646b2a92bd01146d05f2bf01ebc4015c1a0c42c12a846f2a746128e46328f46529046729163102d6240086210094711e52c301610900aa26000cc728d000c710c40172b302c2bb0262b70252b50242b90557d30217ce02b7be0472bd01110a00b2bf01ebc40151050461070c5c1a0c42c11e49931e397a0f763601362400862100961f07d61101d2c301610900aa26000cc728d000c714672910172b302c2bb0262b70252b50242b90a47d30217ce02b10a00b1050699812a64670f797b2a51071359722a42bd0112bf01ebc4015c1a0c42c11e26240086210096170342c301610900aa26000cc728d000c714652900172b302c2bb0262b70252b50242b90a47d30217ce02b10a00b1050469932a34670f797b2a21071349702a12bd0112bf01ebc4015c1a0c42c11e163601362400862100961504b2c301610900aa26000cc728d000c7146328f0172b302c2bb0262b70252b50242b90a47d30217ce02b10a00b1050469932a04670f797b29f10717696c29e2bd0112bf01ebc4015c1a0c42c11e063601362400862100961101d2c301610900aa26000cc728d000c7146128e29da2329ca2529b56229a5de299a2700f634298a2129705c2960b22951082945140f600607cbc4015c1a0c4c70293a29292a1f291a1d290a1b28fa1928ea1728d000cc728d,
0x13b52002ff93b1535890297e306e5de14f46e1e063500fa26000cc728d00099178c4172bf1050b11ff2fe9271525750367cf0d45ca14646e1e0621009a26000cc728d00097d7784172bf1050b11fe20e5db2fd9371975851517df21046e1e063102da26000cc728d00098d7884172bf1050b11fd2fc5bb18996d2fb9162fa0b00190af0285ce08398006910400b56410b1070d346e1e00b3018c710c462400861101d10900aa26000cc728d0007bf77c4172bf10a0b41fc2f97e406310400b1070d37be20f63601361101d10900aa26000cc728d0002b310a1fa0040030940050806e31446c40aa1b01f45171967712f851319576d2f753c1507962f652f1947892f55c22f45be2f35e92f25da20e98c2f19742f09702ef99b0a95932ee5842ed56c2ec5682eb51f0627792ea52204e77c2e97ed2e87de2e77c62e67c22e500700200913f5340d2bc506a26602f26510e26920d26110d78d20c76920b76f20a5ca1465de14f5ba2095c014e97c0d099006d96c14d97210c57418c58809546c03e56a14c56410b2be01726304125f0d125d14b2c114378e14a0b40190af08e0b11875b81ef5cf1ed5f71065e11f22b302c2bb0262b70252b50242b90552bd1937fb0c87d30217e208d7ce02b7c40ce7be04754a0f946e1e026b02e0b3018c710c464c02263e03063500f63102d62400862100961903561703461504b61101d2c3016a26000cc728d0007a550c10b1f900c1b91421b72081b51921b31496d00566e20946ea0930020040051e21bb003bc507c00053d53552e52351e5165121b00080061f40c61b200c35e01c1b91ea36719188b2e4369014bc507c3610fe36504d1b706c3631411b519000718f86f20787b0826cd0818732066c508000052e51e5165121ba1b00051e210a46c03e5a11802be0172c11fe9a82e32b302c2bb0262b70252b50242b90557fb0c87d30217ce02b7be04746e1e064c02262400862100961101d2c3016a26000cc728d0005f72bc10b10600c1b91481b70cd6ba04c0080040031066f81f91b31e21b10f91b51f400508f8a61e43690141bb003bc507c0070cf00054a50c0f92011b600c1b918e0006f81ba1b41b21b01f92e258a10946c03e2be0172c11fc7e51f92b302c2bb0262b70252b50242b90557d30217ce02b7be04799220546e1e063601362400862100961101d2c3016a26000cc728d0005e12bc10b1f22e15812e046c03e2be0172c11fd7db1fa9882df2b302c2bb0262b70252b50242b90557d30217ce02b7be04746e1e062c10562400862100961101d2c3016a26000cc728d0005d72bc10b1f02de0b413740d17c40f17b41117a41317940b17826802f2670fb2650fa26313b2610ca25f0c925d13a76608e26b02ec710c40005b950c0af08e2dd56320446c03e2be0172c12dc96b2db2b302c7d30217bc18d46e1e062400860f0272c3016a26000cc728d0005b82bc2ba2b82b62b410b1ef2da98110846c03e5791472be0172c11402b302c7d302146e1e06240082c3016a26000cc728d0005cf2bc2ba2b82b62b410b1ed0d046c03e57418c2be0172c120397d1465cb1452b302c2bb0262b70252b50242b90550ae0192bd13d7d30217ce02b7be0470b118410a00b78e18b77910710504610717653420251f18a99307f96c1896e31446cc09246e1e00b3018c710c463601362400862100961101d2c301610900aa26000cc728d0005e05bb2671b10b40091ec1f236401c3631f03611ed35f1ea369014000bc43661b91ea2d936401c3631ef3611ec35f1e936901400904c6bb0cd000bc450c3661b71e900400508f0031068a61e436901400904c0070cf6f81886bb102000bc454a50c1b51f42006f910600200400508f8a61e436901400904c0070cf6bb101000bc454a50c1b31e21ff6f910600200400508f8a61e436901400904c0070cf6bb100000bc454a50c1b10f900c1b72011b51881b32001b11ff6f91060020041b91830090f900508f54b0fc7a51870b00190af08e7670c726602f2691374132d84112d740f2d640d2d540b2d49531e25d82d35c82d25bc2d17dc2d07cc2cf7c02ce2631e625f17d25d1772611e52651e75f71fe5cf1405d71fd5e11fc5c01865ba1fb8a61e47fb0c87d30217db1fa7e51f97c40ce7be,
0x11b600c3670401b91421b50b387e0876d00560020040051e21bb00300718f000bc452e52351e51651250c1b21b00081e518e1b800c1b51ad1b70311b30381b11176f91ac6e01ab6d10b200054b5325231ba00918e20a5c014e97210c56a14c46c03e2be0172c11430b413d2670de5b81ef5cf1ed50c1f92b302c5d71f05e11f22bb0262b70252b50242b90557a411976e10d7670ca7d30212bd08f7ce02b7c40ce7be04746e1e062400862100961703461101d2c3016a26000cc728d00026110b1e408fbc50110002bd10b08f00620921820731600074121221020e20c20a1933157e406310400b10721e7c021d63601361318510900aa26000cc728d0002b510a17d31441006140f313419060c710c400041641441240c40a2630b41771e726402f2611e525d17725f17d2631e626913726b02ec710c40005e05d65ce5b92660b413d0070591b005b15f74e20121300105d005c1b015bc53128fc3110005a054b3bf05e0c800c1b91481b70cd1b51021b31011b11006ba19f00200400508f54b1938a61e450c31000913d7fb0c83690141bb0030070027bc18d64c02260f027a26000cc728d000bc42bd10b08f21c0b00190af05e0b3018c710c400092a77c5cf0b418905d92a21c4160610b00194150cb0b52190af02877d04e52330f78d0cc5330b03be00e3b930e8d530d3bd0733bb0af3b71af8cb21b8e51598d315d05800705f02a5ce0835df06f57715c56f1185630209800e09910717d10db7c90df7bd05110600b1050667d301057917610b08d3b510f3c100d05d00505b01b7e3095c1b01e7360377261137240ac71c15e7111ae4131a74111a640b1a540f1a440d1a346e1e04190600b3018c710c463500f62400862305961b08660f02710900aa26000cc728d0005882bf26720917600c1b918e1b51ad1b70311b30381b11176f91ac6e01ab6d10b20081f450f30c76930b5bb18953c15079630a96d17654a0f95340d251f06251719651319552f19450d0de78e21a77905777109676d1aa7890b17671a90b00190af05c9450dd93d0974160614150cb0b521978d0cc5220755330b03be00e3bb0af8d315d5e80ae5e007f5df06f57715c5cb0705c30ab5bf1a85db15b5b911699a0dc9921159910717d10db97d08597515a97113498d0f896b0da10600b1051143b70d77e501a7ed0123bd0433b90658e515958b0ad59305b8d405a05800705b01b05f0d91bb0030070023b510f3c100d05d00510b0217412187390847360377261137240ac4131a7bc506a4111a640b1a540f1a440d1a3c1b01e7d214746e1e04190600b3018c710c463e03063601363500f63102d62400862305962100961903561504b61101d60f02710900aa26000cc728d0005885792bf2672091760040030940050806e31446c40aa1b01f400053d53552e52351e51651250e0080061f430921000620f21720d1a220b1582091a12071a000074e54b21220100c1b91481b70cd1b51021b31011b11006ba19f00200400508f8a61e43690141bb00300700254b19300913dbc501150c1f92bc1067fb0c810a00b10504699307f5e104278f14b46e1e064c02263601310900aa26000cc728d0007a55f725d1060af17c21125c02f25f21626b02ec710c400078c26826626426226017b3085333078e430673730558817a05e0d83be00e3c100d3bd2153b51103b91573bb1563b7112000c1a21105b17a30473701b00058805f05b17a0d82100063be00e2090373b70d720b19e3b921220d0233bb05820f3033bd30273701b8e507271b1118c919d72301f8d103f7333018e12143c100d21300158907456d213575050585300000c1a93a93692691e4173b420605e05b1790d82100063be00e20b19e3b921220f04f2090373bd0733b70d720d0233bb05871b1118c919d73701b8e507272301f8d103f56d0d65890295750367c71557e306e7cf0d410400b1070719740ab97c07099006f3c100d5c20965ca0575de06478c21177819c7700d5c1b01e46e1e063500f62100961903510900aa26000cc728d0003b42bf25d21220610a0b105e05b17813740d17c40f17b41117a41317940b178c710c40002690b413702a05e19b71119a20600621300121111020f15420d19920b19820910f000c1a58b564562,
0x192a05e93c05c78e0420ae0190b118e5c72449792437ca24251a3262612085c90e697b3255d11259832417d424052423f6d23246c83235c30ab9751557c60675160806c41907cc32225d2115cd16c5cb0705c523e5c117e5d623d5e007f5ce0835e80ae5ee23c5f613897f16b97d0d497723b97323a9882399920469800697ec11499a09d9a02389a808c7c81247c41bf10400b3c100d21300105d00551816a5141be107077c1b0157d00b66c62376c20a67ce06810b08f26913746e1e041906026b02e0b3018c710c464c02264423663e03063601362c1056270e562400862305962100961f07d61d1bd61b08661903561703410900aa26000cc728d000bc47e574f52352151f51d2bd1b50b400518e32120e00621132020b23520d2342091132071bc72f2337202327270d905e21805b18e56f31f56d21357323192531e57712392931d58023057505057805d56b12241606193222f92a18941322e40d22d40b22c7851bb77d03a26402f21300125f1ba40f16941512141116826706226307ac1b0152691379211b977316791f16691d0e492708977905741906026b02ec710c4000bc474f5d75cf5cc5ca5c85c65c45c25c052352151f51d51751526025c1b50b40b118e31c8d315d7240ac20800620d0232070397231b88d00792110d83be21220f04920b09c3bd0433b90657260538d405a05800721300105d005c1b015000bc457957657457252151f51d1b505e05a21822b20600620912021115620d0bc3ba00e3b72123b51ac3c100d213001c1b015000bc43be3bc3b820e20a1b505e21200620912020722b21111220d0e3213001c1b015000bc43be3b720e20a1b505e21200621300121111020d19920910f20719b000c1a3b520e20a05e1ac31b8c731a3be00e3bd1653b70e23b911f20e0063bb0583b50bb20d0232071b720915e20b11e05f0453c100d2130018d103f72301f71b11171d16471911d5a015f21117a000c1a74f57456e56c56a51505b18e1881b400c1b90906e10fd53218e6f91ac1b70311b30381b11176d10b200054b5231ba0091880040051e20031e71b114400918e54a0f953303251f06851706751309b52f09a50d0527e30887cf0777c70997c30987df0767bd05110600b1052111bb00300700253404810b08f63500f63102d62100961903561504b60f02710900aa26000cc728d000bc47ed7e55232bd25d0b421100c1b706c1b51901b90901b309e6cd0816c50806e10b50040040031e71b114400918e5330327e306e99006f5de06478c17b26316377731951706751f0687c71557cf0d49740ab97c0705c20965ca0570b00190af04426718b26522a2612295e80ae54a04a1bb00300700226913753404879711c78f14b77819c7700d599a09d7fa07846e1e00b3018c710c464c02263e03063500f621009619035a26000cc728d000bc47ed7e55232bd25d1050b421100e3bf0d83b51103bb1563b711221000620d0ba2090842070b920f04920b09c3bd0433b90657380ad7260538d405a3c100d213001000c1a59358b57905e05920e00e3bd2283bb2273b92263b72253b52248fd1b00580073bf0c805b15f5a11b605f1b526802f2651b47a50e10b420a74e2013c100d21300105d0052670ff0af02826310425f09125d10326b02ec710c4000c1a77c5f75e15de5cf54b52326020a10e78d06426402f0b001926913726b02e0b3018c710c40005de26626226025e25c0b40ae20a0190b10b80af0280b51b377e16277d0b77771b20b3018c710c40005d05cf5c82612081b136401c87d22336111b35f0c66ce11a1b21e65210b650d0527d10db7bd05110600b1050637e50485350946e31423690141bb0033670403630b410b08fbc501187e0876d005663601362305960f02710900aa26000cc728d0005232bd1b00080031e71421b800c1b72081b33181b50b30006e36d11ba1b01421446e20940020040050b56e03170005355321b100800614401c36504d3610fe3630b436719187b16186f22287e08788b22100200400508035f1606dc2206cc0926c40aa6c021f1b01e551f06851706751309b52f09a3690140070027cf0777c70997c30987df076bc501163102d62100961903561504ba26000cc728d00052350c2bd1b21070081e61e9,
0x11810217d202c2b20172bb0262b70252b50242b90552bd08f7ce02b7be04762400862100961101d2c3016a26000cc728d0002c02be10b0210062090ac20b11e7251c171911d57725856b10c21300121117a97f1c2973135c1b05f623059617034a26000cc728d00046d20e20c20610705b18f00c1b706c1b90901b309e1b515f6cd0816e10b50040040031e71b11440091881bb00353404854a04a52203bbc50117e40637d20667fa07800725764c022636013624008a26000cc728d00053251e2bd10516500c1b706c1b90901b309e1b515f6cd0816e10b50040040031e71b114400918853404854a04a52203b5330327e306e7e40637d20667fa0782bc01710400b2b91902b718e2b517d2bb1b02b31fa10b14897d3325753318d13303be00e3bd1651bb003bc507c00718f05f25659232f10707199006d3b51543b70e23bb2553c100d58801b51f1f12c10a5c1b05f74025473604f64c02263601363500f6240082c301610900aa26000cc728d00072246d3b82be20f05b14800e3bd1653b70e220e1f13b91ee3bf0793bb0583b50bb20d0232070398d103f72301f05a00705920e05f04574e20158a1095781085920a954a04a5a010a99204698006999a09d7fa0789a808c10400b1070777ce0682bc0172b91902b718e2b517d2bb1b02b31fa10b1485750d097d1023c100d21300105d0052c10a5c1b05f64c02263e0306360136240086210092c301610900aa26000cc728d00051f46d2be1f10b56e009e0040041b200c0031e71b11445330321b51201b92531b72527e306e20800699006d20b09c5880727261298e40738d50433bc00e3b71e83b91ee21117a05a00705920e05f04574e2010091881bb0030070023c100d21300105d00553404858a10957810852203b5920a954a04a5a010abc5011c1b05f7e40639920469800697d206699a09d7fa0789a808c64c02263e03063601363500f624008a26000cc728d00046d3be3ba3b42bd20e20c20610a1051f12518ee16e74119321300120b16f21115720f11f000c1a5933b920c05e05b1ee19374016e20b16f8ef2513b800e3bd32e3b71e820f32d8df32c73132b3c100d21300121117a000c1a5935823be3ba3b420c05e05b1eb19320b0ec74016e8ef32a213001211112000c1a5933b720e20c05b1e824b7d206610400b1070767de25063102d62400810900aa26000cc728d0002bb10a1b024c7e406310400b10724f7cc24e63601361f07d10900aa26000cc728d0002b910a19024a7d206610400b1071287c424d62400861703410900aa26000cc728d0002b710a18e02c2b20172bb0262b70252b50242b90557d30212bd08f7ce02b7be04762400862100961101d2c3016a26000cc728d00097c2c02be10b14802c2b20172bb0262b70252b50242b90557d30212bd08f7ce02b7be04710a10262400862100961101d2c3016a26000cc728d00097d51f2c02be1020172bd0682b924c2bb24b2b724a7cf0d47e40637d206610400b1070852b517d2b31fa6360136240086210092c301610900aa26000cc728d00097d51f2c02be10a1023290b413700041626910100620f24920d24820b2472091ae20719a0007112122101001481b800c1b70cd1b51021b31011b11000006bb1ba0cd18136601c3651f13631ee3611eb35f1e80008693681812283bc00e3bb2273b92263b72253b52248fd1b005800705b15f3bf0c85a11b605f1b526802f2651b42611192670ff26310425f09125d1037a50e177d0bf0b418e51c3285203278781f55ce0835f613851e0829800699a808c87c1b187a04d10400b36401c10712874e2013670403630b47c41bf3c100d21300105d00587e0be5141bec1b01536901410b08f36107e35f06b6d10b36c20a646e1e026b02ec710c464c02262400861703410900aa26000cc728d000bc47e554b5232bd1b500515f00e3bd1653b911f20e00620d0232070393bf0793b50bb3bb0af3b71af2090ac20b11e72301f8d103f8d31277251c171911d21117a05a00705920e05f04556b1225771235750505a017f5920dd57805d58a09791d24692912692707b41606176e24577a16d7780624150cb26602f40f0eb26503a41308a4110ea40d0e940b0e826304125f0d194a0e79521c09440bd77c028,
0x118f3c100d213001c1b015000bc46eb3be3bc3b83b421020a1b405e1081e91b600c1bb0031b91ea000bc450c3661b41b21b00a926236601c3651b136333f88d26087d22387533e6de25f36901436111b35f0c66ce11a6c61c8000bc45305205181b30080030a50a999a0dc7ed0ed53d0936eb1e221125b59310920d18f3b51ac1b52123bf0753bd0433b906520f04920b09c8d405a72605305800705f14157133d51b24257810856320497933c7cb33b0020049800e00051e600904c7d303b53303251706751309b52f09a50d0525231657e30887c70997c30987df07696b0da7bd05110600b10510a6bb0cd1bb003007002bc50112bc0172b91902b718e2b517d2bb1b02b31fa10b0212c10a505b14821300105d005c1b05f51f1f163e03063500f63102d62400861d1bd61903561504b60f0272c301610900aa26000cc728d00046d2be05f18100700250c266bc51700091c921010071002a00057056251a21205f14119136601c3610fe36314188b22186f22287333a35f160369014bc507c0070f65153396dc2206c33386c021f36504d87b1616cc0926c40aa00052e51e5165121b10080030fe06b35e01c1b400c3690141bb003bc507c0072573610fe86f20736314187320636504d1b706c1b10aa3672651b90901b309e87b0826cd0816c508088f2646e10b500053252e51e5165120051e63371b600c1b93362060062091e21bb0031b31491b112a000bc46eb3be21221020e20c20a1b41e22531b800c1b72521bb0031b31491b112a000bc46eb3be2102091b41e200e3c100d3bb0bc3b70e3000c1a3be3bc3b83b420d05e18f01c3630b436526336726287e08788526188d26000200400516a36111b35f0c66de25f6d625e6c61c81b21e652925d7d933500918854a0f93690141bb0035191245311c750d052bc50117c90df7e11c67bd05163312d62b25c61b08660f027a26000cc728d0005232bd10700616500e3bb0bc3b70e320c1933bf07521125b5230566d11426e20940020040051e21b11445340487e411599310900904c6bb0cd3b51ac53303251706751309b52f09a50d05258b20e3c100d2130011bb00300700220f04920b0ec3bd0433b90657e30887c70997c30987df0767bd051c1b05fbc501172605374005b8d405a63601363500f63102d61903561504b60f027a26000cc728d00059357951e46d2bd10705e05910920e05800705f0455a010a74e20121300105d00558a1095781085920a954a04ac1b05f99204698006999a09d7fa0789a808c64c02263e030636013624008a26000cc728d00046d2bd10505a10a00620903720703973701b72301f58906d5750d099107197d08510600b10509d99b0a920b16f5931ee05f02a56325a20f11f20d12c8bf2593b814871110010b02121117a2130012c10a5c1b05f63e03063500f62100910900aa26000cc728d00046d2be05b14833420a00620d0bc3ba00e20f04f20903720709f3bf0b03bd0733b70d73b512b73701b8e507258906d99106e7e203253216505f04574e20154a04a5a010a7fa0789a808c10400b10708597c0d057401f7221482bc0172b91902b718e2b517d2bb1b02b31fa10b02121117a3c100d21300151f1f12c10a5c1b05f64c02263500f6210092c301610900aa26000cc728d00046d3b82be05b14825897f16b7d00b65201c56ce11a1b200c1b93335761278d20af20a0063ba00e2090373bf0b03bd0733b512b1b706c1b109273701b8e50726cd0811b515f58906d00400499106e00319f3b71e80091887e203252203b5920a95480c054a04a5321657e40637d206699a09d7f81c47fa07810400b10718f20f1481bb003007002bc50112bc0172b91902b718e2b517d2bb1b02b31fa10b02121117a3c100d2130012c10a5c1b05f51f1f120d02320703964c02264a1c363e03063601363500f6240086230592c301610900aa26000cc728d00072246d3b82be05b14804d36401c87b16136111b51f0681b21e67cf07710600b1051147ed0ed53d09335f1606eb12a6cc0921b01e750d1813690140070023670403630b410b08fbc501187e08763e03062100910900aa26000cc728d0005495232bd00800319f1f786918100400400319f6bb0cd3690141bb003bc507c00050d008006,
0x17e20325320b51b515f00400400319f50d1810091885340485e007f5480c054a04a7e40639920467f81c47fa07810400b1071652c10a71bb0030070020b50bf5ce0a826503a2610b710b08f46e1e064c02264a1c363601363500f62305910900aa26000cc728d000bc477d5232be2bd2680b114b11f20e00620b16f2130012090842070b921115720d12c000c1a7393b905e11f0172b91902b718e2b517d2bb1b02b31fa2c10a710b1f246e1e02c3016cc728d0005e12be2bc14820e5920dd58a0979440bd93c05c000c1a5e95e15794170af05e05914126588f2643660a91b309e6e10b51b114450d181007002000bc45355321b40080050b51c75300a51b21121b72696eb1082110d83b51ac1b521220f04920b09c3bf0753bd0433b90657260538d405a57802c7e11c62612080581031b10fe5ce08305f02a0020049800e071110400904c7d303b41605f2130016bb0cd5231650051e6c1b0151bb0030070025210b653303251f0685c90e651912451706751309b52f09a5d11255b911650d052bc50119910717d10db7e30887cf07797b0c57c90df7c70997c30987df07698317196b0da7bd05146e1e063500f63312d63102d6270e562400862305962100961f07d61b08661903561504b60f027a26000cc728d0005ca5622be2bd10705a02c26621010000071150c2121041ac20f15420b1983b41410b510341513041308a92a0f057802c2612085ce08356325a9800e07111008bf1487d303b21117a53303250d05252316505a0072bc0172c10a741605f3c100d21300105d0055c90e62b924e2b724d2bb2502b521d2b320f5d11255b911610b18dc1b0150070029910717e308897b0c57cd24f7c51287df0767c121e7bf0d398317196b0da7bd05146e1e063500f63102d6270e562400861f07d61703461318561101d60f0272c3016a26000cc728d000bc45ca2be10705e05810334d26802f26310425d10326734c26534b25f09177d0bf26b02ec710c40005cf5794144122600b510334a3be00e3bd3493bb3483b92593b73473b53460008bf50c3c014800e3bf0753bd0438d412972704920e00620b12f72b0c157d3453b71af2090ac7251c192f3445d32689853433b91ee3bb05820d0232070398d31278d103f72301f57712357505092912692707b78012e77a1cc77807a26202f5920dd25f08b25d11c9440bd7960445e80ae99a0dc7ed0ed53d0936eb1921b41121b70316d11426e20945340487e411599307f5e110a26704e26503a57805d26120877c02892a05e1b30a51b10fe5ce0830ae0190020049800e000904c0b11400051e67d303b3c100d2130016bb0cd5df06f5cd16c5c90e65d112521117a5210b653303251f0685191245311c751706751309b52f09a50d052523165c1b0151bb00300700299107197f1c27d10db7e30887cf07797b0c57c90df7e11c67c70997c30987df0769831717bd05126913746e1e026b02e0b3018c710c463e03063601363500f63312d63102d6292676270e562400862305962100961f07d61b08661903561504b60f027a26000cc728d000bc45ca4173b42bd1070b405e05b14117920703991f1669371cb72301f5c30ab5db15b57505097515a98d0f893b0ef92708946e1e063102d619035a26000cc728d000c1a5de5ca4173b41070b105e05b14018300904c1b800c6bb0cd1bb0033660a9000bc450c1b61b41b21b011202f2670fb2691ca2650fa26310425f09125d1037660ee77d0bf0b414150d0527bd0512bc01710600b2b718e2bb1b010b0212c11402b93422b53412b302c0af05e5df06f10506692b05d46e1e026b02ec710c462400860f0272c301610900aa26000cc728d0009907d25cf5ca5b85785625325224172be26002c14b25c02f26304125f0d178e0420ae0190b110a26b02e0b3018c710c40005e15de5ca2682662642600b410a1123b600e3bf0d83bb1563bd2153c100d000c1a3b83b421105e0d817b26307a26704e26503a78d06477905777c1892691370b00190b3018c710c400092a5de5cf5ca5222600b40ae14117b26307a78d0647790570005de5ca2682662642600b110a05f46c340269101000c1a4162be05f0062091132071bc00072621221020e20c20a1092553ba00e3b70e220e1e220d,
0x10c400026826626426226025e25c00b00b10900acc728d00010a10610400a0190b3018c710c40000b40b00ae0181f97a40fc54a0f950d18100700200913fbc506a26617b26510e78d20c5de14f99006d26304158809546c03e78e14a2be0165e11f22bd08f2611e47e208d46e1e063500fa26000cc728d00026825e10b0b513d1f22bd08f10a00b1050691070da98108396a1165e014a5cf0bf5b80ee0b411378f0d177c0917670c946e1e062400860f02710900aa26000cc728d000c1a41625f1130de2660c750c1f910a1137a43552be05f7670c9000c1a41625f0b411300620903720709f73701b05a00705f0d905905b5890295780105920127e306e7d20667ec11410400b10713499006f9701a85de0645be1aa0b00190af0425e007f99211372610974119320b35471110021135320d35220f35178c21676c35021300105d0052be05f26913779708b78f0d176a27246e1e00b3018c710c463e03063500f62400861504b10900aa26000cc728d000c1a41625f10a0b41132055e01d193c1d04160614150cb4131cf40b27140f16926617b41116840d1ce26513226307a9371cb91f16678d06492708993b0ef7890b17790570b00190af0445e80ae99a0dc7ed01259305b05800705b0553b520005f02a58a01a5df06f5cb0705c30ab5db15b5650545630207e411599107197d08597515a98d0f87bf0d37bd05110600b21300105d00526127026913710504646e1e04190600b3018c710c463e03063601363500f63102d62100961903561101d60f02710900aa26000cc728d000c1a99279676b7407102bf10a0b411313d5d71f05b81ef5cf1ed2b90a446726f99006d5e11f25880952bb0262b70252b502446c03e2bd08f7e208d7ce02b63500f621009a26000cc728d0002bf26610b0b40c700620f04f20d02320915e20b11e20713173701b72301f71d16471911d7130f158902957503656f11856b0335650547e30887cf0777c90df7c51287bf0d310600b21117a105046c1b01e63601363500f62100961b08661703461101d10900aa26000cc728d0009923b42bf21210a05e05b05521220f0493bf0753bd0433b906520b0ec7260538d405a74005b05810305f02158023057323151d34f2bf1475920dd57805d9251cd41617740d26e40b26d77616326202f25f08b25d11c9440bd7960445e80ae99a0dc7ed0ed53d0936eb1920020046cb26c0051e62130011b41125330325cb07051f0685c90e651706751309b52f09a50d05241513026704e26503a2610b7c1b0150070021b70311b30382691377e308897d0857cf07797b0c57c70997c30987df0767bd05192a05e77c02841326b7d303bbc501146e1e026b02ec710c463e03063500f63102d62100961f07d61903561504b60f027a26000cc728d0009336d05cf5222bd1b01070b40af00802134e21000620f25420b23520d2342091132071bc72023274125672f2337270d900059358157957251c21205f02100c1b50a61b70311b30386c31366d10b21b11ec51413c00818176e13950c08e0ae0190b10a877c0ff5221561b91ea3670c71bb003007002bc506a26613d0b51435de1825ca2035c01865ba1fb5b81ef5cf1ed2b90552c00212bb0262b70252b50245f71065d71f07e208d7ce02b7c40ce7be04710a0160b3018c710c463500f62100961703461101da26000cc728d0005e02be2bc01610c56a14c46c03e2be0212c118697314e5c113976f13c5151366c20a61b400c1b309e1b706c6e10fd6cd18a1b11ec7c40ce5320cc51e10700818110a00b78c13e77814550c08e1050461070851bb0030070020ae01999307f97c070bc506a0b101746e1e00b3018c710c463601362100961703410900aa26000cc728d0005f65e05df5cb5bb5b95222671b80b415620253518b6e31426d01f678f1841b11ec00818150c0f954b0fc7a51871bb003007002bc506a0005f65e05bb5222670b40b10170172b91902b718e2b517d2bb1b02b31fa2c10a746e1e02c3016cc728d0002be2bc10a01602c5cb07097d08546e1e0621009a26000cc728d0005622be2bd10705a02c1c56ce11a5210b61b21127d116b1b706c1b109297e16c6cd0815cc26a51f10277a1cc97c07026217b5ca10a2670a078d0645df06f99106e,
0x10fc54a0f950d0de26600b2651b426336625d3652611197a50e15f61389a808c10400a10b13d10702796a02f5b80ee00076626825e0b50fc0a746e1e0cc728d0002c110a0a706d58809546c03e7e200f10a00a1050469931e399126f10707d97a0f70004672bf0f71370004172690b40cb0cbc710c40004152670b40c41a7c710c40004132671a71a6c710c40004112671a61a4c710c400040f2671a41a3c710c400040d2671a31a5c710c400040b2671a522ec710c40004132650b4192364c710c4000411265191363c710c400040f26518f22dc710c400040d26518d22cc710c400040b26518b26ec710c400040d26318726dc710c400040b263115362c710c400040b25d0b402236164c022a26000cc728d0009a87fa10700008c64c022a26000cc728d0009a810508c07864c022a26000cc728d0007fa1050781c464a1c3a26000cc728d0007f8105114238644236a26000cc728d0009a01050dc0dc63e030a26000cc728d00099a7ec10703009d63e030a26000cc728d00099a10509d11463e030a26000cc728d0007ec10508d115636013a26000cc728d0009927e4107013046636013a26000cc728d000992105046063636013a26000cc728d0007e410506308d63500fa26000cc728d0007e210b00f07163500fa26000cc728d00099110707108863500fa26000cc728d0007e310708806e63500fa26000cc728d0009917e310506e36063312da26000cc728d00098f10712d35f63312da26000cc728d00098f7e11050f80f863102da26000cc728d00098d10702d07663102da26000cc728d0007df10707621063102da26000cc728d00098d7df10517135e62f1f8a26000cc728d00098b7dd10516b35d62c105a26000cc728d0009887da10710523962c105a26000cc728d00098810515a35c62b25ca26000cc728d0009877d910515535b629267a26000cc728d0009857d71050e51716270e5a26000cc728d0009831070e02416270e5a26000cc728d0009837d51050db0e0624008a26000cc728d0009807d2107008069624008a26000cc728d000980105069066624008a26000cc728d0007d21050661c2623059a26000cc728d00097f1070590db623059a26000cc728d0007d11070d416b623059a26000cc728d00097f7d110502b02b621009a26000cc728d0007ce10b009085621009a26000cc728d00097d107085077621009a26000cc728d0007cf1070770d4621009a26000cc728d00097d7cf1050c50c561f07da26000cc728d00097b10707d24361d1bda26000cc728d0009797cb10513535a61b086a26000cc728d0009771070860df61b086a26000cc728d0007c91070df23b61b086a26000cc728d0009777c910513415a619035a26000cc728d000975107035099619035a26000cc728d0007c7107099155619035a26000cc728d0009757c71050ce0ce617034a26000cc728d0007c410b034135617034a26000cc728d000973107128128617034a26000cc728d0007c51070da23a617034a26000cc728d0009737c510509813461504ba26000cc728d00097110704b09861504ba26000cc728d0007c310704704761101da26000cc728d0007be10b01d0d361101da26000cc728d0007bf1070d30da60f027a26000cc728d00096b10702705160f027a26000cc728d0007bd10705135960f027a26000cc728d00096b7bd10518613846e1e00009a95f613823c46e1e00009a15ee1850ae46e1e000099b5e80ae07f46e1e00009935e007f06f46e1e00009905df06f14f46e1e00009915de14f35846e1e000098e5dd18415b46e1e000098c5db15b35746e1e000098a5d918323d46e1e00009895d618235646e1e00009865d517e26846e1e00009845d316f12546e1e00009825d112508346e1e00009815ce08316c46e1e000097e5cd16c07046e1e000097c5cb07014646e1e000097d5ca1460e646e1e000097a5c90e624446e1e00009785c715623e46e1e00009765c514e0ab46e1e00009745c30ab17e46e1e00009725c114314e46e1e00009735c01161a846e1e00009705bf06120946e1e000096d5ba06011646e1e000096a5b902f061419060c710c400041641441241040e40c40a02e1485e00160002c02be2bc2ba2b82b62b42b201902f26b02ec71,
0x14153bc3b42bf21020e2082061050b105e0d40433bc00e8d41293b70e272704920e0062091203b91ee3bf0793bb0583b50bb20d0232070398d103f72301f5750367cf0c597c0705ca08992612151e08220b0fc87a04d56b03336401c7c509836704097214387e0be3630c236107e35f06b5c00e40040041b411291c1d221117a0030561b70311b30385140c805a0076d10941b114450d18105920e05f04500918874e20158a01a5780105920125a003c3690141bb0030070023c100d21300105d0057e40637d20667ec08d7fa078bc503dc1b01e00054b5355325234152bf1050b10ac00c1b92821b52811b70311b30381b11176c42806e327f6d10b20081f450f37451337352207551f07951727e3be00e3b70d78c93728c53718e51593bb0588d11b88c137071a1b771636f53c27d9440bd5e80ae99a0303bd0433b90657ed0128d405a59305b05800705b0f173609f72203971213174119320600620d0002090ac53427c93c05c5e007f9920fb52f36e58036d3b51ac56936c9372767da1059891825d736b20f11c20b0fc05f02a71110057801058902957503656d0d656b03356505456302021127b2be05f3c100d21300105d005c1b0151bb00300700253327abc503d41402e4131927d20089810835cf02893b0a10ae0180b10b10b50fa41119140f18f40d18d40b18b78c10e7881327851bb77d03a5df06f5db15b10b01d2691012640229910717e30887cf0777c70997c50da7c304798d02d7bf0d37bd05100041626226025e10700001c36504d36704087b08287e0be3630c236107e35f06b0040041b41120030561b70311b30386d10941b114450d18100918854a2798fc2785a003c7fa00051f0795220753be00e3bd0438d405a8d11b805800705b01f5750363690141bb0030070023b912c3b70e33bb0bc3c100d05d0057cf077bc503dc1b01e7220230005795355324153b42bf20d1070af05e0002376c716a51936a0040041b41120030561b70311b30386d10941b114450d18100918854a2798fc2785a003c7fa0005220753be00e3bb0af8d315d8cb21b57715c7d10d456f1187c90df7240ac71c15e3b90653bd0733b70d78d405a8e515905800705b01b5890291bb0030070023c100d05d0057e3088bc503dc1b01e7360370005795355324153b42bf2091070af05e0ac0946e31420020041b11440050b51bb0030070021b50b3000bc46d15355320080941be6c20a60040041b411250d1810030561b70311b30380070f6000bc46d05235141b00080c80c854a3695a11809521c05f61389a80000007fa4153bf2bf1070af05e00000705905305b01b5780105890297d20087e308810600a10b0c71050692670c42be05f05d0059810830b50fac1b0155cf02825f091269101bc503d77d03a73604f72704900041641526520f0af05e11c11d71811e05a00705905372709c00057956a20b05e05c0fc00620d0ba2090842070b920f04920b09c7380ad72605305800705b05505f02a3b520071110056505456302058a01a21300105d0057bf0d37bd0517e4013000c1a9925815792bf21010a1070fb19320b0ec74005b05800705b05505f02a71110021127320f27520d2743b520058a01a5650545630205920122be05f21300105d005c1b015bc503d7ec03041402e41116840f16999b0ae40d1ce4131cf7e401392707b91f2775e904493b0a193727699307f0ae0185e110a0b10b15df06f5cb0705c30ab5db15b99107197d08597503598d02d7bf0d37bd0511060fb40b02279711c78836877819c78c17b7700d525c00b10b0c72670c40b50fa26910100041626426226025e0220c72be0165e11f22bd08f00026610b0b40c71482bd0112bf01ebc4015c1a0fb5e007f99204610400a00041625d10a1060b40fb1b720617871b1113b51ac05a00705f0d905905b72610974119320b36756d0d67c70ce9740ab5c20960b00180af04420f27520d2742112735e80ae10b0c759201257801079711c7700d52670c42691017d20667ec08d99a09d2be05f21300105d005000c1a41625d1050b40fb0c441402e4131a74111a640b1a540f1a440d1a30004162670b40c413f00818150c0fb007002bc506a26600b2650fa26313b25d13a2610ca7660fc00026825e0b50fa,
0x11b90aa1b50227111001bb00321300105d005008181bc503d10b0c7c1b01e78f04150c0f90070cf00054a4152bf26826626326021020e0b40220062090f420b12f20d02320703972d0a272b0c172301f05a00705920e05f02a5630207bd18696a02f5b81729141d457f0a357d0f357503658a01a5780105920127d91557d70e57cf0c57e40637d20667ec08d10400a10708598617e98416f97c0707111005d40c35d20f25ca05721300105d00550c0f978217478012e77807ac1b01e00054a4152bf26321020e1b81b410a0b10ac0062090f420b12f20d02320703972d0a272b0c172301f05a00705920e05f02a7111002111d720f1d641738756302057d0f357503657f0a358a01a5780105920122be1482bd0525e007f7bd1867d70e57cf0c57d91557e40639920467d20667ec08d10400a10702798617e98416f97c07096a02f5d40c35d20f25ca0575b81720b00180af02e92417351c1d56cb3869141d450c04c21300105d0056bb0cdc1b0151bb00310b0c7bc503d78217478012e77807a0004152682662632601b90b40090aa1cd7761635c90e697b07d10600a10504699307f5e104278f04100092526310a0af02e00a10707d10504697a0e699307f5c81cd5e10420ae0180b102293d27c93a27a53527f5321ab6e22816e11ad92417351c1d56cb26c78f0417761630004152631b510a0b400902221a5e007f99204610400a10707199006f5de0ef00093c93b78e10a0b10222826c42801b800c1b53855170d41b11176d938420f04f20903720709f3bd0733b512b73701b8e507205a00705920e05f02a5630207bd18696a02f1b70311b30385b81726d10b29141d400818150c0f954b0aa58738352a38271110021127b7e10f893222f5851517df17158902958a01a5780105920122be05f21300105d005c1b0151bb003007002522130bc503d41402e5d618298815a41119140f18f40d18d40b18b7e306e99006f5de06478c10e98e1845dc28978a3817851bb98c15b5da0b141308a0b001892a1890af0285ce0837e40639800697d20667ec08d10400a10700078813277d03a26402210b0c72670c40b50fa26910100041626226025e0000aa20a00620d0ba7382888e738052f37f5350ac8e12145330b03be0b45170d420f04f20903720709f3bd0733b512b73701b8e507205a00705920e05f04500918874e20158a01a5780105920125a003c1bb00321300105d0057e40637d20667ec08d7fa078bc503dc1b01e00058858658454b5234152bf2101050b10aa0c57ce03697c07057403f5ca0898d007992612151e08100400400308787f0406cc06c3660a91b61121b30c65192869211b95292875c514e9771347c81181b50b36d00c81b108053c37e93128556e1645151d28ee16e5d517e9871557d80a357e0a272c28471c28391d0e45c114397309805a0077c403305905b56a0fc50d18157801059201205d0050070027d20667ec08dc1b01ebc503d7410ec00052e5235164153bf2bf20b1050b105e0080aa0806c40aa0040040030936eb12a00053d5161b100800608037d5c715692237c97913551a37b7ca37a87637957037836001c3630b436504d87b16135f1606c837771e37636704087e08700200400508051f1216cc0926c40aa9270891b00d75cb0701b30c697d0c55292875192867ce0365151d29312859211b957403f91d0e45d517e5c514e8d00585c11439871559771343ba00e9730987d80a37c81183b91ee3b71e87c403357e0a256e16405a0071b71d356a0fc72c28471c28305920e20a00658a01a57801059201236901400700220d0bc3c100d21300105d0055170d47e40637d20667ec08dbc503dc1b01e0005234153be3bc3b42bf21020e2082061050b105e0080b411250d1811b50b30070f66d00c8000bc45235141b61b21b00080d726388526136401c3670403630b487e08700200400516a36111b35f0c66d625e6c61c8369014007002000bc45285235181b30080c60bc3ba00e3b912c3b70e33c100d000c1a3be3bc3b420d05e0bc27e3be00e3bb0bc3b912c3b70e320c00620b19e8c919d71b11156d0d67c70ce9740ab5c216691e37505a00705920e58a01a5780105920123c100d21300105d0057e40637d20667ec08dc1b01e000517,
0x105f02a71110059201257801058902956b0335650545630207ec0307d20087e30887c50da7bf0d37bd05110600a10506999b0ae9810835e90445cf0280ae0180b107a21138b20f1db20d1dc2be05f0b50fa26910110b1e47971da77d0b726000021300105d005c1b015bc503d00041625e0000002630220b50fa26910100041626025e00002241402e0004162632600b402215820a10974f0457270d905e07c57f0a357d0f356b03358a01a5780105920125a003c7d91557d70e57c50987e40637d20667ec08d7fa07810400a10712898617e98416f97214320d1dc20f1db2be05f2130015d40c35d20f25c0175269101c1b07a7821d978028a76e10d00041626121010a0b107a28b2060062090f472b0c172d0a220b0fc05a00721300105d00505920e000c1a59358b57e57c57956a21020e20c05e07c00620728b2090f472b0c172d0a205a00720b0fc05920e05f04557f0a357d0f356b03358a01a5780105920125a003c7d91557d70e57c50987e40637d20667ec08d7fa07810400a10712898617e98416f9721435d40c35d20f25c01750b00180af0285ce08398008774e20154a0cf5140f620d1dc20f1db7971da7821d978028a77d0b776e10d26000026302e41503d00607c2be05f21300105d005c1b07a10b0c70b50fa26910126706a211170000bc541625e03d00620903720709f73701b05a00705905b5920127ec03099b0ae5e90447411930ae01820b0fc0b117505f02a5780105890295c114356b0335630207111007d20087e30889731287c50da7bd05121300105d00510600ac1b07a10506900098079676f74f5152bf21020e20c10a0b408702e93326bc1b07a10b0c72670c492b08a41217740d18740b1150004164142630b402e0165e11482bd0112bf01ebc4015000c1b10a07a00620d1a220b1582091a12071a074f02e0b00180af07a2111d720f1d610b0c72be05f21300178f0412691012670c4000c1a93292a4162630b402e00620d0ba2090842070b920f0497380ad72605305800705b05520b0fc3b520005f02a58a01a57801056b0335650545630207e40137d20087c50da7bf0d37bd05110600a10504671110098108399307f21300105d0055cf05e5e1042000c1a93292a78e2bf21010a0af07a12f20a0062090f472d0a257f0a37d915598617e5d40c378217472b0c157d0f37d70e598416f5d20f278012e20d02320703972301f5750367cf0c597c0705ca05777807a05a00705920e05f04558a01a5780105920125a003c7e40637d20667ec08d7fa07810400a1070e09821255d00b821300105d00577e1d8000c1a74f2bf26321020e10a0b102e0062090f420b12f20d02320703972d0a272b0c172301f05a00705920e05f04557f0a357d0f357503658a01a5780105920125a003c7d91557d70e57cf0c57e40637d20667ec08d7fa07810400a10708598617e98416f97c0705d40c35d20f25ca0570b00180af02e74e20154a02220f1d62111d72be05f21300105d00510b0c7c1b01578217478012e77807a2670c4269101bc503d0004164152632600b402201c36504d36704087b08287e0be0040040030566d10b33630c236107e35f06b1b40871b30a91b108153c27d52138a51d1730091885221309440bd5e80ae99a0307ed01259305b7410ec51f12192912677a1cc92502e92a05e5ce0839800087d30105790fc20a00620d0ba2090842070b97380ad05800705b05592707b3b520005f02a58a01a5cd16c5cb07056b0335650545630207e401397f05997d0857c50da7bf0d37bd05110600a10504699307f7111003690141bb0030070025e104221300105d005bc503d78f04177807ac1b01e00054b4152bf26321020e10a0af02e0930020040050816eb12a6cc09200053d51e1b10080060811c50040040030936eb1496ce11a00053d5201b30080060a93890040040030876ca1f387f0403660a91b611250d181007002000bc452351c1b41b21b00080873881b000c1b70311b30386d10b26ca1d552213092a05e5ce0839800087d30105790fc20a00620d0ba2090842070b97380ad05800705b0553b520005f02a58a01a56b0335650545630207e40137c50da7bf0d37bd05110600a10504699307f51d1735e104292502e0ae0180b10ac,
0x15e12600b102e0f954b20150d1810070020091c9bc517021002c74f045213001c1b0150005a157905f02c1435c00e497309891c1227c403356a0fc20a00620f04f20903773701b58907493b0ef5df06f9911ff78d39426200b25d1783b50bb20d0232070398d103f72301f21117a05a00705920e58a01a5780105920122690cb7e40637d20667ec08d0b501e41600021300105d005c1b0150005742bf26626426025e10a1050b105e02e21720e00620d1a220b1582091a12071a074f045213001c1b0150005a157921005f02c14b77c20a2bf09558907493b0ef5df06f99106e7e20325320b51b515f53404800400400319f0091885e007f5ce08352203b5480c054a04a5f61387e40639920469800697d20667f81147fa0789a808c10400a10b08f1070210b00180af02c2690cb1bb0030070020b501ebc5011416000c1b0150002bd26002110251e10777814597c0705ca02c2bf09558907493b0a15df06f99106e7e203278c0a05320b526600b1b515f26304126503a25f08b00400478e04277c02879604400319f00918825d17c7a40f55340485e007f5ce08352203b5e80ae5480c054a04a5f61387e40639920469800697d206699a09d7f81147fa0789a808c2690cb10400a2c10a71bb0030070020b501e10b08f107021bc50114160000002bd2600af02c0b67d102b97e16c5cc12677a16d5200a91b21121b108151f06277907b92812392605057612757403f8d20af8d00583ba00e1b71d33b71e83b91ee20a00620d0bc3b512b20f04f20903720709f3bf0b03bd07373701b8e507221117a05a00705920e05f0455a017f5920dd9521c09440bd58907458a09757805d93b0a193c05c92a05e0ae0180b106478c0a026610a26503a77c20a5df06f99106e7e20325320b51b515f00400450d18100319f00918874e2015340485e007f5ce08352203b53c0ed5e80ae5480c054a04a5f61387e40639920469800697d20667ec08d99a09d7f81147fa0789a808c10400a1bb0030070022690cb10b08f107021bc50110b501e4160003c100d21300105d005c1b0150005ca2bd26002c02c05b02205f02a5633939151722bf14757805d71110492a18950d0de77d04e26600b25f1ba25d0d52651322631d87731677710967890b177f0b87671a90b00180af0215ce0839800087d303b5231652690cb0070025c514e5c30ab5db15b5d11255b902f0b501ebc501197708697503598d02d9830e096b027416000213001c1b0150002bd2601070211403b50bb8d103f5750509270895df06f5cb07099107197d085416000c1b0150001070b105e05b02239252b3917da10588739098918236601c36538f5d738e89038d9330210020040051e651309b51f06852f09a3630c236107e35f06b1b41121b70311b30386d10941b114400904c50d0527c30475340487e401399307f5e110a26704e26503a77c0285ce0839800087d303b6bb0cd5231652690cb5df06f5330325cb0705170673690141bb0030070020b501e9910717e308897d0857cf0777c70997df0767bd051bc50114160000002bd2601070af02138c0581035621ca05f1b57660ee71110450d052bc50112bc0192bf02e2680fa25f01e5cb0705b902f97d08596b0277bd05110600a2bb1b02b91902b718e2b517d2b31fa2c10a710b02210503d213001c1b0150002600b501e0bf77c20a5df06f99106e7e20325320b51b515f00400400319f0091881bb00300700254a04a5480c052203b534048bc50112bc0192bb1b02b91902b718e2b517d2b31fa2c10a75e007f5ce0835f61382bf02e10b0227e40639920469800697d20667f81147fa0789a808cc1b0150002601050b503d1b67a50e15a003c5f61387fa0789a808c10400a10702e2680fa25f01e10b0220002bf2600b502e0ee7671ca2680fa5b902f56302025f01e96b0277bd0510002bf2601070b502e20b76820d5ba06096c14d56410b46c03e2be0162680fa5e11f225f01e2bd08f7be01d00010b0b502214a78f0d15e11f22bd08f10a00a1050699810835cf0bf77c09110702796a02f5b80ee7670c900025f0b501e00025f113c1b0150004160000165e11482bf01e2bd011bc4015000c1b01500620903720713173701b7130f105a00705905b74119320b0fc,
0x13bf0793bb0588d103f57505092707b77806251e08287a04d36401c36704087e0be3630c236107e35f06b0040041b41120030561b70311b30381b11446d10945330a078d0a150d1815df06f00918899106e5340d254a13352204e3690141bb0030070027e202993a0743bd0433b906526600bbc51e158801b8d412926503a25f08b40f0eb05a0073b502525d17c77c02879604494a0e705f02c7a40f55ce0835e80ae5ee1855a003c5f613841308a98006999a09d9a00dc7fa0789a808c5cb00c2630414110ea40d0e940b0e892a0f010400a2be0192bb1b02b91902b718e2b517d2b31fa2c10a778e04293c05c2690cb05905357801710701d2bd02110b0095e00160b501e73604f7270494160003c100d05d005c1b01500026020f0af02611021000620f15420d19920b19820910f20719b213001c1b0150003b505e02501c36504d36704087b08287e0be3630c236107e35f06b0040041b41120030561b70311b30386d10945330a078d0a15df06f99106e7e202993a07458801b73609f1b108151f06250d18177907b00918892605054a13353c15052204e5340d23690141bb00300700257401f26600bbc51e105a00726503a25f08b40f0eb05920e25d17c77c02879604494a0e705f02c7a40f55ce0835920125e80ae5ee1855a003c5f61389800697ec08d99a09d9a00dc7fa0789a808c41308a5cb00c26304158a0974110ea40d0e940b0e810400a92a0f02be0192bb1b02b91902b718e2b517d2b31fa2c10a778e04293c05c2690cb10701d5780172bd02110b0095e00160b501e72203941600005d005c1b0150002602070af02400620f04f20903720d02320703973701b72301f21117a05a00705901d20b0fc05f00f58902957503656b0335630202be0192bb1b02b91902b718e2b517d2b31fa2c10a75780172bd02110b0097e30887cf0777c50da7bd05121300105d005c1b0150002601070af01d1415e80ae99a0307ed01259320e05f00f56302058a0972be0192bb1b02b91902b718e2b517d2b31fa2c10a793c05c5780172bd02110b0095e00167bd051416000c1b0150002601070af05901d05e5ce08398000810600a1050667d30102be0192bb1b02b91902b718e2b517d2b31fa2c10a72bd02110b00992b05d4160000005782600af0170839800085cf05e7d301092b05d5790fc20a0062110d83b911f20d0ba2070b92090847380ad0ae0180b11d105800705b05593c1d03b520005f00f58a01a56b0335650545630207e40137c50da7bf0d37bd05110600a10504620f0162be0192bb1b02b91902b718e2b517d2b31fa2c10a72bd02110b0090b501e99307f41600021300105d005c1b0150005e02600160839800085cf05e7d301092b05d0ae0185790530b11d105800793c1d005b01b05f00f58a01a5890295630207e40137e30887bd05110600a1050462be0192bb1b02b91902b718e2b517d2b31fa2c10a799307f2bd02110b0090b501e73604f72704941600005d005c1b0150005e026020f0161c9008181007002bc517050c10421000620f24920d24820b2472091ae20719a71002a213001c1b01500056205f00f0d097d14646c03e57418c5cb00c2be00f7ce0092bd02100026010b0090165e11480002be2bc00f00c1b90901b309e1b706c1b50a66e10fd6cd18a6c31361b11ec5320cc51413c00818178c13e76e13950c08e5de14f5c01165ba0601bb0030070025b81ef99006d97210c96c14dbc506a51e10758809556a14c56410b2b90a446c03e2660c75e11f27e200f7c40347be01d10a00a1050c52bb0262b70252b50247ce0365741529263997781450ae0181070850b10172bd0210b501e4670f797c0704160000005cb2bf26000c0ff77d0a85220175cf1ed5f71065ba06096c14d2bb0262b70252b502456410b2b90a446c03e2660c77ce0097be01d10a00a4670f71050462be01699307f5e102e2bd0210b501e10708500097d2600b10171835d839898b16b9343977dc3965821eb3bf07951e10726602e3b50bb26522a25f3953bb05820d0238d103f72301f05a00705920e05f02c57503658a01a5780105920125a003c7cf0c57781fe7e40637d20667ec08d7fa07810400a2be14810b1f22bd02110708541600005d005c1b01500097d,
0x151939c51719651319550d0de6bb0cd78d06477b26a78b28926600b76d1aa7671a91bb003007002bc51e12651325df06f5cd16c5dd18425f1ba40f16956b0335bf0615b902f2631d825d0d57790577890b12690cb40d1ce4111684131cf40b27199107197f05998f12d7731675c514e97708691f28c56d0d67c70997c50da97104b5db15b98d02d96b0275cb00c77f0b87710960b00180b501e05800793b15392715293719705f00f5890295750365c30ab5851515d11255630207e30887cf0779750357df0769830e07bd05110600a10500605b0010af00d2be0192bb1b02b91902b718e2b517d2b31fa2c10a72bd02110b00941600005d005c1b0150002602100012691b61126eb1081b52123bf0753bd0433b906520f0498d405a72605320b0fc3b502505d005c1b015000bc457956a52250c2102081b21b005e05900e20e05800705f02c5a003c58a01a7e40635780105920127d20667ec08d7fa07805d005c1b0150002bf10505a00600620f04f20903773701b20b0fc56b00e5780105890147d206610400a10702205f39b20d02320703972301f5750509270895cb00c2be0192bb1b02b91902b718e2b517d2b31fa2c10a70b00180af00d2bd02110b0090b501e41600021300105d005c1b01500026021005b0010ef5df06f99106e93a0747e20294160000005892bf1050b10140e491c1225c11439730987c403341600000056b2bf1050b100e00e3b91ee3b71e820d0bc3bd01405a0073b502505920e05f02c58a01a5920125a003c7e40637ec08d7fa07810400a10701d57801720f0263bf01c3bb0162be0192bb1b02b91902b718e2b517d2b31fa2c10a72bd02110b0093c100d05d005c1b0150002602100af00d0811b00d71b30a900918854a13351524553c15076f2461b71d352116d77b1265cd16c97f02b1bb00300700252204e51f062bc51e126600b26503a2630415c114397309891c1227c403356a0fc20a0062090849281237d015c77907b77c02825f08b41308a4110ea40d0e940b0e878e04225d17c40f0eb73828857612792605057403f5ce0839800697960445e80ae99a09d92a0f093c05c5e00167a40f594a0e72070248e739a8d20af8d005820d0bc05a0073b502505920e05f02c58a01a5920125ee1855a003c5f61385cb00c7e40637ec08d9a00dc7fa0789a808c2be0192bb1b02b91902b718e2b517d2b31fa2c10a72690cb10400a2bd02110b0090b501e3bd01410701d57801720f0263bf01c41600021300105d005c1b0150003bb2602100af0161201b41121b70311b303820800620d02372301f57505092707b77806251e0146d10941b11445330a078d0a120b09c5df06f99106e93a0747e202958807250d1815340d27261298e40730091881bb00300700254a13352204ebc51e126600b26503a25f08b40f0eb05a00725d17c77c02879604494a0e705f02c7a40f55ce0835e80ae5ee1855a003c5f61385cb00c2630414110ea40d0e940b0e898006999a09d9a00dc7fa0789a808c41308a2be0192bb1b02b91902b718e2b517d2b31fa2c10a778e04293c05c2690cb10400a92a0f005905a2bd02110b0095e00160b501e10701d57801720702420f0263bf01c8d504341600021300105d005c1b0150003bd2602100af0140798d103f57505092707b77806251e0141b114453301c00918854a13352204e5340d21bb00300700226600bbc51e126503a25f08b40f0eb05a00725d17c77c02805920e79604494a0e705f02c7a40f55ce0835920125e80ae5ee1855a003c5f61385cb00c26304158a0974110ea40d0e940b0e89800697ec08d99a09d9a00dc7fa0789a808c41308a2be0192bb1b02b91902b718e2b517d2b31fa2c10a778e04293c05c2690cb10400a92a0f02bd02110b0095e00160b501e10701d57801741600005d005c1b0150003bf2600af01c0212611de2bc01979c1dd2bf0295ee1857e306e9a00dc10400a10707199006f5de0a193a0745880728e40b02bb1b02b91902b718e2b517d2b31fa2c10a778c0a04160000005333bf26710a0af05b01c04d36401c36704087b0823630c236107e35f06b87e0be0040040030563690141b411250d1811b70311b30380070026d1094000bc453553252351e1b00080140e23b600e,
0x13a21b60d76d323f1b30c61b108052925d5252405191245170675151bf7d91557d50db7c91347c70ce7c509898617e98212597614e9740ab9721430040045d40c35d00b85c41675c20965c017500319f0b00180091880af1dd0b50e152203b53c0ed5ee1855480c054a04a5f61387d20667ec08d9a00dc7f81147fa0789a808c10400a1070051bb003007002bc50112bc0192bf0002bb1b02b91902b718e2b517d2b31fa2c10a710b1e47a411979d1de7821d977e1627723a17701df76e10d2600010000002085ce0835c90e69800085d11259830e097b07d7d303b523165007002bc50112bc0192bf0002bb1b02b91902b718e2b517d2b31fa2c10a710b1e42600010001070050253b400005f0090002bf00007f9920135e105c7e501a93d09758b20e5920127ec03099b0ae5e90445780100ae0180b51b37d20089810830b10b85cf2085d11255c90e69830e097b07d10600a10500605800705b00b10b1e47971da77e1627771b226000141600005d005c1b0150003b42bf05e00017920713193b1539271529371977130f158902957503658515156505491f2777e30887cf0775c30ab9750357df0767bf0d30ae0180b10b80b51b35d11255c90e69830e097b07d10600a10500b10b1e477e1627771b27701df260001416000c1b0150003b42bf05e05b00b0899261799371cb91f28c5cb0705db15b56d0d62071317130f15650547bf1fc93b15358901497d1fe98d1fd7c70ce9740ab5c20960b00180af1dd0b50e13b50255ee1855f613805f0099a00dc9a808c10b1e47a411979d1de7893a077d0b77792297701df260001416000c1b0150002bf10505b00b39f7130f105a00610400a1070515650547bf1fc0b50fa7bc02026939e56200f25f27210b1e477d0b776b2707670ca2600014160000002bf05f0090d83b91573b502505f00f5630207bd05110600a10500605b17a2be0192bd0212bb1b02b91902b718e2b517d2b31fa2c10a710b009210001c1b01500026000118992b05d77d04e5ce0839800087d301057900e5231e51b10fe1b30a50020040051e600904c5330a053139d52f19420917652116d51f062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4293953536 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4293953536) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4293953536 12 c_Sw_m5s4_4293953536 (by decide +kernel)

theorem lb_m5s4_4293953536 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4293953536 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4293953536 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4293953536

def f_2 (x : Fin 5 → Bool) : Bool := (4243621888 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := lb_m5s4_4243621888

def f_3 (x : Fin 5 → Bool) : Bool := (4293953536 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 5 ≤ t := lb_m5s4_4293953536

def f_1 (x : Fin 6 → Bool) : Bool := (18445335602548178944 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340282365574058491812355340164239720448 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 7 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 7 sub_1

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [8, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98524__k8

theorem PEqualNP.Outside.V_meta_98524__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574058491812355340164239720448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574058491812355340164239720448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98524__k8.upper, PEqualNP.Outside.V_meta_98524__k8.lower_0⟩
