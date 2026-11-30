import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98838__k8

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

def f_m5s3_4293951488 (x : Fin 5 → Bool) : Bool := (4293951488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293951488 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f000000000000000000000000000000000000000000000000008000000000097800012e96800000000000000000000000000000000000000000059800000000000000000000000000000000000000000000000000000000000000000010e00000000000000000000000000000000000000000000000000000086800000000000000000000000000000000000000000000000000000000000000000000000000000000000000081002d2bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004389000001580000000000000000000000000000000000000000000000000000000000000000000000000000005706c002a000a4500000000580034800000000000000000000000000000000000000000000000000000000000000000000000000000000000f0481380000000000000003580000680019c00000000000000000000000000000000000000000000000000000000000000000000000000005a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a000000000000000000002840000000000000000000037000000033000000000000000000000000000000000000000000000000000000001bc0000000000032800010048db02813090442000818015aac55aa9520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000544000020d9ecc0000000000000000000000000000000000000000000000000000000000000622e21910a00000001a800002e6920000000000000000000000000000000000000000001a60000000000000000c675002e272000000001430000000000000000000000000000000000000000000000000000000000000000000001110000000000000000000000000000000000990000000000000000000000000000000000008780000000000000009d80000000000000006a8000000000000000000000000000000000002600000000011600000012e0000541fe7453295480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065461920000000000000000000000000000000000000000001a12a001fd1e0098800007d4280000000000000000000000000000000000048c000000228da513600000009800000000000000000000000000000000000000000000000000000045c0000000000000000000000000000000000000000000000000002d800000000000009f00000004700000000000000000000000000000000000000000006e802ad55aa30ea6a20b1000a0b0f0101e1d,
0x100000000000000000000000000000000000000000000000000000000000be760000000e0af94884000000000823f4a4000000000000000000000000000000000000000000000000000000015b93000005bb780000000000118c20000000009bd1c0000000000000000000000000000000000000000000000000000000000000000000000000000004480000000000000000000000000000000000000096000000000000000000000000000000000000004400000000000000000027a000000000000000000d600000000000000000000000000000000000000254000000002a4000000128000049c005a76000000000001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04740000000010800000000000000000000000000000000000000000000000000000000000019e000046c000000334600000000012b19000000000000000000000000000000000000000000000000012400000000000000004c0055c0000640016400000000000004b00000000000000000000000000000000000000000000000000000000000000000000000000000004721800000000000000000000000000000000000000000000000000000000000000000000000000002de160000000000000002800000000000029800008d00000000000000000000000000000000000000000000000000000000001be00000000083000000000000000000b5af8016a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c360036c00004e8000000000000000000000000000000000000000000000000000000000000000000000000007e18002bc00f6003cde200198000000000000000000000000000000000000000000000000000000000000000018c0000001f600000000000b70bc016d7d000000000001a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244000000000000000000000000000000000000000000126000000000f50000000000000000000000000000000243148a80000000000000009f800000000000000000001ae000000000007a0000000000000000000000000000012400000000000003c80000384a0000000000000078000b8c462800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060b38000031184c00000000000000000000000000000000000000000000000000000000060192d04f0000000004080290000000000000000000000000000000000000000000000009280000000000000005f8009c000000000009b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005880000000000000000000000000000000000000000000000000000000000000000000b0b669f4a0000000000000001650000000000000000000000000000000000000000000d8a752c00000000000000000000000000000000000000000000000000000000000053698000000000000000000000000000000000000000000000000000000000000226000000000000000000000000000000000000000000000000000000000000202000000000230000000000000271050041a0f0800000000000001f9160000000000000000000ba8dfaa04f271366f00000000000000000000000000000000000000000000000000000000000004a1e8f8783b1d1f0bc7b3d1e5b546a2d12b559ac0000000000000000000026a009a4ce64cb66592c75eaed723519003e1eef90631c00e81c284060200001ce15050380000751344a3400001d601001640000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000c000000000000c8000000000000000000000000000000000390000000730240000728b4000000000000000000000000000000000000000000000000058800000000000000000000ae00003900000000000000580000000004e8000000000420076b8c000000000005400001c41f00001c20777001dea70000000000000178bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000001c4000000158440000000000000000000000000000000000000000000000000000000000000ee000026800000006840000000000ba1a914000000000000000000000000000000000000000000000000000000e60000000001c0000112000000072260000000000011da2000000000000000000000000000000000000000000000000000000000000000000000000000042a400000000000000000000000000000000000b000000000000000000000000000000000000000004263e00000000000000000141000000000000013e379e00000000000000000000000000000000002a8000000000000000001248c0000000000d74800ba900000001040000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc000000000001a89600,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293951488 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293951488

def c_Sw_m5s3_4293951488 : List ℕ := [0x15bd5b759846f34e3011550aa05707c00420709d2030132010121ff0111fd0101fb00f2050225ea00c0b00030ad07275a0c54661257061244121235631223550c473b0c344709b3f208205d05e5430c25be04146e01735609a4bb07149b0062090020af0017f00009db0e000076373c5b734e3011550aa0570090af00a1ab0401af0621ad02d1a90431a704f5c604a5b40c15be04105600e05d0a02fb0612f90602f705f2fd04e0590812ff04d1b109f7160c070e0bf70c0807040be3000e145b12145312074f11f74711e2aa03f2a711d5fe0b45f60b36c211c40611b3fe0b62a907f6ba11a46d0324840bd4300bc47603542202346e01741a01a46402e7610447780bb6280ba76a05561a02176201961201f7580380aa0030ad03461002b41803100401c0030a12a51192a311857311755611654e0b50b101b2ad04c00703300904b56b07e56807c60807793300b35609a1b300905b00d9870374d80584ca0074c20054c10184b80084af0b04a70af0af0017f00009db0e00005614112051550a10152f70392f903a2fb03b2fd03d2ff03c1b00e130301498703700093247746f46545a4523002ab1550050e10030ab0440b102261002b2041150ad0b976003246c07d05800e05704105d05a5bf0435bc0b85b40b71a80e13551147471131a71123fe0b641803156807c54e0b535609a05b00d9870374c10180af0017f00009db0e000093247746f46545a4523002ab1b01550050e100a1af0301ab0421ad0745bf05e5b505a05c0e11b300998703700047746f46545a4523001b01a81a60e10152ff07b2fd05d2fb07a2f90792f70781ae00a1ab0e11ad0e23030141b300998703700047746f45a4523001b01a81a605c0e11115aa11005800e0570415bf02d05b00d98703700046f45a1ad05c0e210f5a210e05800e05704a5c704005b00d9870370004774521ab05c0e110d2a803f2a710c6a710b69f10a4070b45ff1093ff0b35f71080ac0030ab01f0b101b2ab0b261301a6080776b00b141b02f4c20054b80084af0b04a70af0af0017f00009db0e000056a55754f4112ac2a42a22050030a10ae41b0ad35402220400420709d2030132010121ff0111fd0101fb00f6130765ea00c0b00030ab0380ad05c76203e75902e73a05b46e07546505a4460595bf02d5b40745970731ac00a1a71071a91061ab1051af10435609a1b30099870374c20054b800849b0062090020af0017f00009db0e00002fe2fc2fa2f82f61b005d0a01035d410205c0499870370004854313011b109f0153010492fd03d2ff03c2fb03b2f903a2f70391b000a1af0ac1ad0ab1ab0aa1a90a91a70a85d50a748510105800e05709b05d1004460ff6290a60b001635609a3030141b300905b00d9870374d80587f00009db0e00005eb20709d0153010492fd03d2ff03c2fb03b2f903a2f70391b000a1af0fe1ad0731ab0a51a90a41a70a35960fd3030141b300998703700044705c05709b0a134d09b34f09d35109f3530fc34b09a3550a22060fb9870373590a09db0e000035609a0042030132010121ff0111fd0101fb00f5ea00c0b00030ad07275a0fa0ab0387590f93520a13550f83510e434f0e334d0e234b0e13570f72070f620500b9320374bb0714b800849b0063590a02090020af0017f00009db0e00009870370042030132010121ff0111fd0101fb00f5ea00c0b00030ab0197630f50ad05774a0f420500b93203720709f4c20054ab05649b0062090020af0017f00009db0e00009873510e40042030132010121ff0111fd0101fb00f5ea00c0b00030ad09e7420f320500b0ab05593203720709d76b09c4ca0074a302049b0062090020af0017f00009db0e000098734f0e30042030132010121ff0111fd0101fb00f5ea00c0b00030ab0197630f20ad05473e0f120500b93203720709b4c200549f05349b0062090020af0017f00009db0e000098734d0e20042030132010121ff0111fd0101fb00f5ea00c0b00030ab0197630f00ad04873c0ef20500b93203720709a4c200549d01e49b0062090020af0017f00009db0e000098734b0e10ee7ef0ed7ed0ec4460eb3fa0520060ea05a0e97f100649a0e89320379860e70ae0e67f30e57eb0e47e90e37e70e27e50e17e30e00009db0e0,
0x10001b01a70ab09f0153010802ff07b46e01705d0387620192fd05d2fb07a2f90792f707835609a3030149870374c20057f00009db0e00001af0ab0810d060606a40e0b341902b61104476003246c0817560d170c1474621462fe0152fb1452f91442f71435b214242202341a01a93300b20400430108020701600909c2fd0d905800e1ff02a46e0172010291fd0281fb0270b101b2030261550b405705505d03861a02176201961201f60802535609a30301405b00d9870374ca0074c20054c10184b80084b702c2090027f00009db0e00001ad0ab0741415f51403fc13f74413e54c13d45013c15201d15708d54b08c00401c0030b03fb06d5f313b5a013a15b0d81590d715d0240070337420d642202341a01a93300b44e0d520400430108020701600909c05800e1ff02a46e0172010291fd0281fb0270b101b2030261550b405705505d03861a02176201961201f60802559e0d435609a05b00d9870374ca0074c20054b80084a51394a30202090027f00009db0e00001b01ab0ab05a0741ac00a1a90b71a71385b505a1b113746402e7580381af0301ab0425bf05e30108046e01776201935609a1b30099870374c20054b80087f00009db0e00000ab05d0380152fb0612f90602f705f71606947603576a0552fd04e2ff04d70e05130108070408b46e01746402e76201975803835609a3030149870374ca0074c20054b80087f00009db0e00000ab05705507c5bc0d35b60d25b506259908a1ae00a1ab0401ad02d1a90431a704f5c604a5be04105600e05d0a01b109f4840bd4300bc0590807780bb6280ba2ff04d7040be2fb0612f90602f705f7160c02fd04e70e0bf42202341a01a4100472040042070164760351ff02a2010291fd0281fb0270b101b20302676a05561a02161201f60802535609a1b300905b00d9870374d80584ca0074c20054b80082090027f00009db0e000046f3010ab08008070d08146d03276104461002b4180b340f0af42202341a01a93300b20400420701600909c1ff02a2010291fd0281fb0270b101b2030261550b461a02161201f60802535609a4ca0074c20054c10184b80082090027f00009db0e00003010ab0590800a14100472040042070161ff02a2010291fd0281fb0270b101b20302661a02161201f60802556005035609a4ca0074c20054b80082090027f00009db0e00001550ab0b41367021354630d17570d060606a2040042070161ff02a2010291fd0281fb0270b101b20302661a02161201f60802535609a4ca0074c20054b80084b702c2090027f00009db0e000040f3010ab0590af0cf56b0ce15a01d15908915706c15306b56104b15d02441a01a41004793300b2040042070161ff02a2010291fd0281fb0270b101b20302661a02161201f60802535609a4ca0074c20054b80082090027f00009db0e00001540ab00909c01d15b0cf15908915706c15306b56b0ce56104b0080b341004741902b40f06a6080886110346070460ac0030b108761a0862040af15507c34f09c0ab03875902e4650c115d0249330c64220cd41a06371606970e05176203e76a08535609a4ca0074c10184b80084b702c0af0017f00009db0e00005bd5b75b459847746f30105707c1342aa03f2a71332a51322a31312a907f6ba0cc00201c00503156813015a0b32ad04c00703300093242341b41840e1540080b303f2a70cb2a90ca15801d15712f2ab12e2a512d2a312c55f12b6b912a15308456903100401c0030b02ad04c15d02400703300093242341b41840e15a1540080b312915801d1570c91530c856a02f57208300042341b15c15a1540030b00042030682010671fd0661ff0651fb0646110346070465f30365ed0450ac0032070160b10af35609a4c10184b702c4a302049d01e2090020af0017f00009db0e000076334e2040aa0af00420709d2030132010121ff0111fd0101fb00f5ea00c49b0062090027f00009db0e000076334e2040b10af00420709d2030132010121ff0111fd0101fb00f5ea00c0b00030ad0b976003246c1282050a170c0804100c741803100401c0090af73d12744912656807c00302f41a06300703370e05176203e9330c656b07e56005035609a4c101849b0062090020af0017f00009db0e0000,
0x160808875902e46508b70504d2fe01530106341b01842202361a07076b0352fd04e47704a70e05105600e0590d544f0d615d02474309e2fb1592f91582f715759e0d493300b2040160ac0035c70401b101f0ab01935609a30301405b00d9870374ca0074b80084a30200af0017f00009db0e000046f1ab0b005c0240835730c900201c00508c54a08d15601d15302800705215d0243fb06d93300b5f30362040160ac0030ab0194a30200af0017f00009db0e000042315a1581540b00080280c857208300201c0070520050de3fb06d3f50dd5f30365ed0452040160ac0035440dc0ab0194a302049d01e0af0017f00009db0e00004231530b00080280a156005000041120515502708200801c3f30900050c700715600302f5eb08f4110a156b07e5600505430c22040160ac0031540180ab01949b0060af0017f00009db0e000042341b0b001815515a01d1591541571531531525420820080b341902b40f06a61103460704615d0243f309093300b5eb08f2040160ac0030ab0194c10184b702c49b0060af0017f00009db0e000042341b1540b001800420709d2030132010121ff0111fd0101fb00f2050225ea00c49b0062090027f00009db0e00007633540b102600a1ad0981a90971a70965a709559b09459909305800e05704145709244b09144906f74b05773f05473d0481af0301ab0421b101f35609a1b300905b00d9870374ab05649f05349d01e7f00009db0e00005be46f0ad05c02500420709d2030132010121ff0111fd0101fb00f2050225ea00c0b00030ad05c73a05b4460595970255bf05e46e0177620210ab01935609a49b0062090020af0017f00009db0e000035405d0210731ac00a1a90a41a70a31af0301ab0421b101f1b30099870370005be5970250a51aa00a1af08a59815159605944906f44705b73d04873b05c0ac0030b10222040211ad02d1a90431a704f5be07546f03e1b101f0ab01935609a1b300998703749d01e49b0060af0017f00009db0e000076235405d02100420709d2030132010121ff0111fd0101fb00f5ea00c0b001649b0062090027f00009db0e000076220405d0210682020042010671fd0661ff0651fb0642070166110346070465f30365ed0450ac0030ab01935609a4c10184b702c4a302049d01e2090020af0017f00009db0e00002040b001601f35506e2040042030682010671fd0661ff0651fb0646110346070465f30365ed0450ac0032070160b10210ab01935609a4c10184b702c4a302049d01e2090020af0017f00009db0e00001b101f01f2040042030682010671fd0661ff0651fb0646110346070465f30365ed0450ac0032070160b10210ab01935609a4c10184b702c4a302049d01e2090020af0017f00009db0e00003541b101f04905d0db5c71503000152f70392f903a2fb03b2fd03d2ff03c47708576b0da42308635402220400420709d2030132010121ff0111fd0101fb00f61b0875ea00c35609a3030149870374ca00749b0062090027f00009db0e00001b10b102114f59605944705b3f309005c04973b05c5eb08f3000150ac0032f70392f903a2fb03b2fd03d2ff03c0b10220ab01935609a30301498703749b0060af0017f00009db0e00003542051b101f01f46e01776201935609a4c20057f00009db0e00000ab0190152f70392f903a2fb03b2fd03d2ff03c1b001f30108030301498703700046f0ab01f04461002b41803176003256808446c07d00401c00703300302f56b08e15201d15b14e15914d15714c5bc0b800909c15d02441a01a93300b2040041ff02a2010291fd0281fb0272030261a800a1ab05a1a709f05800e05d0380570551550b41ad0741af08161a02161201f2070160b101b60802530108046e01776201935609a1b300905b00d9870374ca0074c20054c10184b80082090027f00009db0e00001b00ab01f01c00302f00503156b08e56808415201d15714b15914a15b14941902b61104476003246c07d5bc14815d02400703341a01a93300b20400430108020701605800e00909c1ff02a46e0172010291fd0281fb0270b101b20302605d0380570551550b461a02176201961201f60802535609a05b00d9870374ca0074c20054c10184b80082090027f00009db0e0,
0x100a1ab0401ad02d1a90431a704f1af0625c60db5be0755b416e05c00347708546f03e46516d76b0da7630ae75916c42308641b0ad41107761b08761307660901b0b006e2040023540011b101f35609a1b30099870374ca0074c20054b80087f00009db0e000000000e05709b0590034460c373a0c43f216b5ea00c0b006e20400235400135609a05b00d98703749b0067f00009db0e000005c0030ac1ae00a1ad0ab1ab0aa1a90a91a70a85d50a748516a7791694311686290a60b006e2040023540011b101f35609a1b30099870374d80587f00009db0e00000590030042030132010121ff0111fd0101fb00f5ea00c0b00162070a235400149b0062090027f00009db0e000020400209d2060042050222030132010121ff0111fd0101fb00f5ea00c0b000149b0062090027f00009db0e00003540010981ac00a1a90971a70965a709559b0945990931af0301ab04245709244b09144906f5bf0df74b05773f05473d04846f02405800e05d02105700b0ac0031b101f0ab01935609a1b300905b00d9870374ab05649f05349d01e0af0017f00009db0e00003540b000105d1ae00a1ad0d92fc0152ff16770f00b2fb0612f90602f705f1a91661a71657160691ab0405c604a47603576a07061b02342301841a01a61209976301730102546f02405d0212040160ac0031b101f0ab01935609a3030141b30099870374ca0074c20050af0017f00009db0e00003540b005700b03f2ab1642a90ca2a70cb2a51632a316215801d15302815701c00904b15502741004760808875902e56002646508b3fb06d3f50dd2ad04c15d16115b16070504d00715f5f30365ed04593300b1ac00a1af0305bf15e2fe0152fd04e4230180b107641a01a6120997630171b101f35609a3030141b30099870374c20054b80084a302049d01e7f00009db0e000070f46e3002fa2f82f62051aa1a81a60ad05700b0b22aa03f2a907f6b00b16ba0cc00201c00508c0070522a715d2a515c2a315b54a08d2ad04c00093241b4113fa15700801c02f00201c0050de56b08e5440dc00041b3f415300800602808915801d15706c15505015306b00056015c15a02600a1ad0981a90971a70961af0301ab0425a709559b0945990935bf0df05800e0570697170cd47603576a07061b02342301841a01a45709244b09144906f61209974b05773f05473d0487630172040160ac00346f02405d0211b101f0ab01935609a1b300905b00d9870374ca0074c20054ab05649f05349d01e0af0017f00009db0e00003543010b002505170f06341b01842202361a07076b03547707c05600e05915a4670c53000152ff07b2fb07a2f90792f70785bc0d35b60d259908a75b0722fd05d5b50621ae00a1ad02d1a90431a704f5be0251ab0242040160ac0030b102605d02176203e1b101f0ab01935609a3030141b300905b00d9870374ca0074bb0710af0017f00009db0e000046f35402401d15706c15306b56104b00802815b0d81590d7155027410047]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293951488 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293951488) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293951488 12 c_Sw_m5s3_4293951488 (by decide +kernel)

theorem lb_m5s3_4293951488 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293951488 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293951488 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293951488

def f_m5s3_4294934528 (x : Fin 5 → Bool) : Bool := (4294934528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294934528 : List ℕ := [0x14b8000000000000000006d0000000000000000007100000000000000000037c00000000015c56c0070c000000000000000004a400000000000000000591f6001e879000000006619765995650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b6759a0000016c000000000000001097f40000000000ce7f00000000001bd6f000000000016b001fb00000001330013200000000aa00000000000019f00000000000000033dff00000000000000000000000000000000000000006700000000000000012c000000000000199001ab6a9a96a1a7000004a127499258540051c000dcf700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d01c0011f4791d470000000000023044000000000000000005b000000000000000000000002e00000000000000000000000000000000000000000000000015c0000000000000000000000588000000000000000000000000000000000000000000000001ec00001190000000000000001640000000000000000000000548000000000000000000000052c00000000000000000000002dc000000046000000000000032c00000000000000000000001f4f00000000117000000000028c00000000000045800001461f800220751d0731c800866142fdcb729c97200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7000000000000000000000000000000000000000000000000000000000000000000000000000001eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000053800000d3348c432400000000f0002e55857400000000015659e09000000000000095418005940000000001be4d000000000000000055000fc2c0000000000069809b80000000000001388040037400000000009f8000000000000000000015068250000000000000390e2000000000000000754006c0000000000000644000000000000001e100157370000000000000000fe0000000218000000000019c00001ae6418f4698e634001604a0fc490f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000685ed12cf23ac00000461143011000820005a166000005a8002ec0024000001bb4dc000000000100408ca19000001b90013b00000001b6000007e8007dd3a778003a800000002048e148000000038d2f00000000006dc0053151000002300074c0000000001b50000000000000e75352448d22485203600057c00001d0691150a815020130080503409,
0x1000000000000000000000000000000000000000000000000007a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c0ec00000004060d0020609435000000000084000334000000000000000005548500000000000000000000394000000000000001040d866000000000000000000be2b0008140000000001c20008b002040000000000705933980080c0000000000a810847000000000000000000bc4b400000000000000000759b1000000000000000701920000000000000000013c3ecde0000000000000006fcff000000000085800000001f12a000000002b5ecfd58c0000000520f800000000380003d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689fe001d800000000d5090180000000000000001700000207000000000033000000005a40000000244980000000000000006e936000000000040c00000001e9070000000000000004c5307e4000000000000000e06cdf800000000ec27400681390000050c0000000000000d09c000000000000000000ab000000000000000000003840000000001d400000678af0000000000000000012b6c80000000001d10000066d3d00000748d700000698000000000000000f3001a500000002170000000041000005b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000001856090d5fc0000017000004440060400000002680000000000000000000000178000000000000000000000030c0000000000000000000000088000000021d840010c5f8001b8000000000000000000000032000000000000000000000001b40000000001830000000000084000000000000000000000020800000000000000000000002e800000000000000000000001fc00000000000060000000001bc000000000000000000000025c0000000000000010b00000144006bd4400000000005f40009c0000000000000000000000000006318b629896200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000794000000000000000000000000000000000000000000000000000000000000000000000000001e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b0000000000000003e43916800000000000026c00000000000000000210000000000000000004d400001cd000000000014c00001e200000000002b4000000000000000002a4000015e00000000002b80000000000000000019400000002f40000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bddd568e9000000000000000001cf000000000000000000000000000000000000000000000001dc564b20000000000000000000076dda7640000000000000000000000000000000000000001e02c400000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000000000000000000000003b4485b800001421300000000000000000077c0000000000000000000061369ad0000000000000000000005145715124410f42800000000010e00000000000000000000000000000000000000000000000000000000008a290a5364a629dc6505404fd3e2d8b52d0b37314a525e37d00000000000000000018cd6188a114108288d413c93280600004e1e58644d8706406001761c11401c04000005d4290480c000005e01000c0b6b0db340010001b0000000000000000000000000000000000000000000000000000000000000000000000000007bc0000000000000000000000000000000000000000000000000000000007b8000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000005d00a000005cc860000000000000400000000000000c000000000000800000000000001b00000000000c500000000000bc005e57206800000000000020000000000008d00000000000e8000017117c00000000001f000005c032000005bc0f5f0005e831000000000000000174f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540000006b000000002e0780000000074000000010c1600000000002660f8440000000000000008353d5400000000000000030800000000000000000000338385600000000000000025800584000000000000000c7000000000000000000001dc785800000000000000002c3b8920000000000000003040054c000000000000000fa739d7000000000000000278d13d4000000000000000c68290500000000f1000001d84d7b000000000000000071225a300000000265dc000a08f7d4000006a84c00001c784800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007980000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294934528 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s3_4294934528

def c_Sw_m5s3_4294934528 : List ℕ := [0x108a2ad00f15d0026ed0dd5a80dc59c0db00093245845044c3012a21a71520570080051180121ad0541ab0531a90671a70661af03b5ad0655a50465991295b403405600c05d02a5971121b11173f31770590a76fc0526f40644080794000336e81285580635500513001161520019330da15d12315b12215912115712015511f3551ae54411546401645d02145502044702675801c75103274902b73b0274490500ac00473d1760ab0150b10256090105eb0872020073560d92010741ff0731fd0721fb0711b301105b00b98706f4b80094b101f4a901949b00e2090060af0037f00009db16e0003f52062040051151ad59602a05c08998706f0004463f23011b11170292f70a62f90a52fb0d82fd0a42ff0a31b01ac30302898706f00093235430020411600115904e15b04f15705f15504d15d0029331ab2a20142ad1aa2ab1a92a91a82a71a72a51a66941a51530d70005443f500511511e60a01d0aa0040ad0775fa1180b10255eb0744ba00d4ab02e49b00e0af0037f00009db16e00020107411d60a01d0aa0040ad0d05f21170b10255eb0734ba00d4a303949b00e0af0037f00009db16e0001ff07311c60a01d0aa0040ad04c5ee1160b10255eb0724ba00d49f01e49b00e0af0037f00009db16e0001fd07211b60a01d0aa0040ad0885ec1150b10255eb0714ba00d49d03149b00e0af0037f00009db16e0001fb0710142ab1272a91262a71252a51246921a45431a32a30781520012ad00f0090d615d12315b12215912115712015511f0009325453f53f30051771a25ec0a220400720111e1ff11d1fd11c1fb11b20301060a01d6080150aa0042070130ad0704ba00d4b800949d0312090060af0037f00009db16e00073d3f53570b01761a15621a00080622aa0142a90d52a70612a50a02a304f15a0012ad00f15d00215904515704415502f1530430009326b056041341117500115904515704415502f15306056101700800800519f0030d46a219e15d00200709c15b0d56b311a0009324134114022a92a62a42a20d400115704415502f15306056101700800800519d0030d46b319c69a19b15d00200700a15b0611590a10009324134113fa2a72a42a217400115502f15306056101700800800519a0030d46b319969619815d00200700a15b0a01590d315709f0009324134113f62a52a217301700807856004315200115d00215b04f15904e15504d15705f0009324134113f42a31721972aa0142a91962a71952a51942a31930006d02ac17119205800c05703a5b70d25a609e05b00b98706f0004674561ad05c17019159e19005800c05703a5b70d105b00b98706f00046744e1ab05c16f18f1ae0121ad18e1a918d1a718c1ab1191b301198706f0005971b011218b2fe0292fd18a2fb1892f91882f718730302898706f0007243001100072030102011181ff1171fd1161fb11560801c5fb0775f30d05ef04c5ed0880ac0040ab0427591103521143551860b10255eb17335117234f17134d17034b16f35718520711220501893206f4b80094ab02e4a303949f01e49d03149b00e3591132090060af0037f00009db16e00098706f01820400720711293206f2030872010741ff0731fd0721fb0712090069db16e0009875eb1730072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b1843530867501830ad07674a18220501893206f2071114ba00d4ab02e49b00e2090060af0037f00009db16e0009873511720072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b1813531107581800ad09d74217f20501893206f20710f4ba00d4a303949b00e2090060af0037f00009db16e00098734f1710072010741ff0731fd0721fb07120304b5ea0250b00040ab02d3530860ad07520710e20510d75b10c75010b73e10a4ba00d49f01e49b00e2090060af0037f00009db16e00098734d1700072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b17e35308675017d0ad07073c17c20501893206f2071094ba00d49d03149b00e2090060af0037f00009db16e00098734b16f17b44617a7ee1797ed17805a1777f100e49a17640209c0060cf93206f9861750ae1747f31737eb1727e91717e71707e516f7e316e0009db16e,
0x10af0037f00009db16e0005b65b55a54133f620515a1581560d01cf5420f23f307d5eb08e0ac0040ab01560902241101700800800513c0030235630f156002f15400115d00200700a0b10f09330185ef0ef15314c4b800949f01e49b00e0af0037f00009db16e0005474133f620515a1581560d000115508d15708b15314b55103354b0ae54d0e00040080090175601751591ce00305b6b105a2aa0142a90d42a71742a51733fd14a5f51cd3fb0b65f30d02a317241002260801c7590164650247050592fe0292fd0b505d02a4010583f707c3f50a244702615b0ee2ad00f15d00200700a5971125f90ed5ef04c5ed08873b0279330182fb0b42f90b32f70b235606230302898706f4b80094a90194a508c4a303949f01e49d03149b00e7f00009db16e0004134023002051b01ad0ad0570a006234b10934f10f3511113551442060d934d0a098706f9db16e0003560621cc6ff0e42fc0292fb1cb5ae1332f91492f714830302898706f00045e3002fe1ab05c0570e41ca1ac0121ab1c91a91c81a71c71b301198706f0005d41b01ae0cf0292f70a62f90a52fb0d82fd0a42ff0a31b011259614705600c0591c672411005d0ec4851464461452060072030876290305ea0252010741ff0731fd0721fb07130302805b00b98706f4d801a49b00e2090067f00009db16e0003002040b109c0374310360040086290300090d60b01763f414300314235410a5530e94020865440d71520011550e715b0e86d017173c0501570b01590b12ad00f15d00200700a44807b9330185980664d801a7f00009db16e0003573002051b01a705908600800507900302340905641201b60105560a01d0aa0040b114120411635510b0090eb5630ea5580635530e91520011550e715b0e81570b01590b115d0029330cf35308600709c0ad03273c05075002144807b45c0355ac0af5980664ba00d4b101f0af0037f00009db16e0004023573001b01a705908600115b05715904915703e15504815303d58103c0020080050374310360090476d01712040072ad00f15d00220304b6290309330cf0b017600709c2071443f41432010741ff0731fd0721fb0714d801a2090067f00009db16e00073d40235735535210b0080050790090170031424090564100225600435580635530e96010556080151520017500210aa00415d00200700a0ad07715b0e81550e71590b145c0351570b05ac0af0b11419330185fa07a4b80094b101f4ab02e0af0037f00009db16e0004033573543002051b01a705910a1c52fe0292fd1402fb13f2f913e2f713d30302898706f0003001af05c0d510e20600720510d20304b0b00040ab02d75b10c35308675010b0ad07573e10a2010741ff0731fd0721fb0714ba00d49f01e2090060af0037f00009db16e00034d0a01c43521142060d998706f3591139db16e00035635435034e34c34a0620622aa0142a90d52a70612a50a02ad00f0009322a215b0080610142ab0622a706115a0011591392a90a96a50df55313815708b54b0ae3fb1c32a512b1550e654713c3f71c24050a86f91c14030ad6f71c06ef1bf69912a6eb1be3f90de6ed13b05800c0571182ad00f15d00205b00b98706f00093246545e45a45845645245044e44c44a3012a21b015205c0080050df0142ab0622a706115a00115713655b1352a513140b1346a713015513a55712f6ff0e45ae1bd2a90a91591396a50df5531384070ac4050a84030ad6fb0ab6f908a6f70e55aa0685a81375a609e1ac0121ab11c1a911b1a71181af03b2ad00f15d0025b40341b301198706f00093246545e45a45845645245044e44c44a3012a21b01520570080051180142ab0622a50a015a00115512e2a91bc2a71bb54f0aa3ff12d1591ba6ab1b96f312c15713655b13540b1346ff0e42ad00f15d0025ae1335a20e300093245e45244e3012a21ab15205700800511c0142ab0622a706115a0011591b82a91322a51316a713055712f4070ac6fb0ab5aa1b71570e215512e54f0aa3ff12d6f312c2ad00f15d0025a20e100093245a45244a3012a21a915205700800511b0142ab0622a706115a0011571b61591b51551b454d0e03fd1b35551b25491b16f11b05a01af2a90a92a512b6a50df69912a4050a83f90de6f9,
0x145f0c245308144702675801c7530c17470c073b0270ac0040ab0156090102020072070130b109c2050d95a20e31aa0b05971121b10a33560622010741ff0731fd0721fb07105b00b98706f4b80094b30bf4a707f49b00e2090060af0037f00009db16e0003001570a40a62f60292f90a52fb0d82fd0a42ff0a330302898706f0003001b10a30040ab05c0ad02777904073a02648506944602a05c0d55d40be1ae0121ad0ef7050592fe0292fb0e62fd0e72f90e02f70e81a70b01a91df9330da15d1500b10e959711254a08b3560623030281b301198706f4d801a49b00e0af0037f00009db16e0003001b01aa1570b00a040307a41201b20400720301060801c75901646502460a06a05600c75b02c0590bd46717045b06d45706c74f09574b0765fb0770ac0040ab0ef05d1de2070130b10e95b21555aa0683560622010741ff0731fd0721fb07105b00b98706f4ba00d4b80094af06b4ab02e2090060af0037f00009db16e0007043002fc1b01ad1570ef0292f70a62f90a52fd0a42ff0a31b00121ad0941a70932fb0bc1a90e11ab16f5b11545a50416f50a75a30bb44f07e46105d4550204530817430f47551537490917471525f20b66040b75f80585f61513fa0ae40c0904000333fe0aa0040081af0d50030233010f80090f700700a05800c41201b4100224300f69330da05702420400715d15046602c46401620301020701358003e56304a55c0ba55008054e0e254a08b6280f575a02d60a01d7580426080153560622010741ff0731fd0721fb0713030281b301105b00b98706f4d801a4ba00d4b80094b503f4a90194a707f4a30392090067f00009db16e0007045b31570b00ab05c0ef00800303c0050376d01712ad00f00700a93301843103658003e00904720409c6290304d801a7f00009db16e0003001570b10e913d1ae0121ad0b21b301198706f0002f71b01aa1a81a60e800115904915703e15504815303d58103c0020080050376d017115b0ee2ad00f15d00200700a93301843103600904720409c6290300b00040ab05c0ad02777904073a02648506944602a05c0b51ac0125d40cf1af1405971123560621b301198706f4d801a49b00e0af0037f00009db16e0003002fd1b01aa1a81a60e713f1ae0121ad0b41b301198706f0002fb1b01aa1a81a60e613e1ae0121ad0b31b301198706f0002f91b01aa1a81a60e00040ab0150ad0776090225fa07a4110174020eb0080e05531dd0b114f5600441560d415b1dc1591db60a0f34120d99330184ba00d4b80094ab02e0af0037f00009db16e0003002051b01ab0d91da2fe0292fd1d92fb1d82aa0142a911a6b21d72f91492f71480040080030232ad00f00700a2a305f2a509f56304a2a709230302898706f0009324133001b01ab1570080e016f05d02a46602c44f07e44702675a06a74309d73b0270ac0040b10f05ef0ef5971193f70d90ab01d60b01b3560624ba00d4a303949f01e49b00e0af0037f00009db16e0004123002051ab0d900115b05715904915703e15504815303d58103c0020080050374310360090476290306d01710b00040ab01d2ad00f15d00200700a0ad04c60b01b9330185ee07c4d801a4ba00d49f01e0af0037f00009db16e0004123f73002051ab0d90080030230090170050335630f156002f55008d15400115314c5460d43fd14a5f51d67440b94501d55a01d44010583fb0b65f90915f30f474802074207e45404144e16f05800c05d0695d40cf1b114d05703a48404046602c41002277805c75a02d6080150aa0040ad04c5ee07c15d00200700a1af03b3f60d00b114f9330185b70d15b40b85a405360a0f335606205b00b98706f4d801a4ba00d4b80094a90194a508c4a303949f01e0af0037f00009db16e0004132051ab15a1581560d40e00040080091d354c14b54b1d20031d11520011550e615d00200700a0009325463fc3fa3f715a1581560d400c05904105d06905703a45502048404046602c74909177805c75a02d0aa0040ad14e5f80586040b740003340c0900040080091d00030235630ea55c08f5500511520011550e65470d015d00200700a5d40cf0b10f01af03b9330181b114d5ef0ef35606205b00b98706f4d801a4ba00d4b503f4a901949f01e,
0x12010741ff0731fd0721fb0713030281b301105b00b98706f4cc1ee4c41ed4b80092090060af0037f00009db16e0003000b005c02800115904515502f1530435610170080b415b0ee40905640716140307a6010555ff1605fb15f75002174e06d74a06c45c03545a0bd4561705ac0545aa0681ac0121a907c5b410070505915d00200700a93301841002241201b1a708620400705800c46602c4640162030100570a075a02d60a01d7580426080150aa0040ad0771570a41ab0a51b10a32070131af0d53560622010741ff0731fd0721fb0711b301105b00b98706f4ba00d4b80094b101f4af06b4ab02e2090060af0037f00009db16e0003002ff0b005c0590011590ff1550c91530635590790040080030235630b300041340840640215c15a1560080060b41ec1580011550f11530ea00056315c15a1560b307c3f60d05ef1eb15915815b15973e09693301841201b44a0fe20400705800c2030100570a060a01d6080150aa0040ad0771570a41b10a32070135b70c35a406759a0fd3560622010741ff0731fd0721fb07105b00b98706f4ba00d4b800949f01e2090060af0037f00009db16e0005b53001a90b005c07c1ea5c01e91a80121ad0b57111e81af0d505d02a4470fc6e71e75971121ab0a51b10a31b301198706f0004713002fd1a60590b11e65c81e51a80121ad0b47191e41af0d505d02a4470fc6e71e35971121ab0a51b10a31b301198706f0004793002fb1a60590b00b31ac0121a91e21ab0a51b10a31af0d51b301198706f0003002f91a605c0a60121ad0d21a90c31a70c81af03b5b603a5b403446602c4640161ab0a51b10a375a02d7580423560621b301198706f4ba00d4b80097f00009db16e0003000ab0570a01e12fc0292fb0bc6fd0656f50465ac0fb5a40671a80121a70a62f915b2f715a2ff05970402446401675801c6090102020072050a06ed0dd1ad1e005600c0590fa59c0771af0d505d02a59711245d0214590c74550204510b944d06e4470261ab0a51b10a375103274d0c674902b7450f97410c573b0273560622010741ff0731fd0721fb0713030281b301105b00b98706f4b80094b101f4ad0c44a90194a508c4a105e49b00e2090067f00009db16e0003002060ad07700115b05715904915504815303d58103c0020080050376d01712ad00f15d00200700a93301843103600904720409c6290300b00040ad02b7480204540466f40bc2fa0292fd15d6f908a5a80dc0ab02d75b02c46703a1570a45b70c85a409335606230302898706f4d801a4ba00d4a90190af0037f00009db16e0004584503002fe2f82f61a70570a60f200806154315e15a0d01590b12a317241002260801c75901646502441201b70505960a06a2fe02975b02c2fd15d2fb0bc46703a6f908a6f50465b70c85b415c5a80dc5a40931a60121a90a02f915b2f715a6ed0dd1af0d559c07705d02a2070135971124590c745502044d06e3f707c3f50a24470263f307d0b10251570a41ab0a51b10a374d0c674902b7410c55ef04c5ed08873b0275eb08e9330183560623030281b301198706f4ba00d4b80094ad0c44a90194a105e49f01e49d03149b00e7f00009db16e0003002051ac0ad0570a001b60a06a4130d075b02c3f707c15b15915915846703a5ef04c1570a41b10a39330185b70c35b41575a40673560624ba00d49f01e7f00009db16e0003002051a90ad0570a00a040307a5fb07741201b20400720301060801c75901646502460a06a70505905600c75b02c2fe0290590bd4671702fd0b52fb0b42f90b32f70b25aa0681ac0121af0d505d02a45b06d45706c44702659711274f09574b07673b0271ab0a51b10a31a91561a70db3560622010741ff0731fd0721fb0713030281b301105b00b98706f4ba00d4b80094af06b4ab02e49b00e2090067f00009db16e00059c3002060ad0770e42ff05970402405600c0590bb05d02a46401645f0c245308144702675801c7530c17470c073b0270ac0040ab0156090102020072070130b109c2050d95a20e35971121b10a33560622010741ff0731fd0721fb07105b00b98706f4b80094b30bf4a707f49b00e2090060af0037f00009db16e0003001ab0a50592fe0e470402405600c0590bb05d02a464016,
0x14022051560770121ad0541ab0531a90fd1a70665ad0355a504159b0fe59907b45d02145502044b09644905075103274902b73f07573d0700ac0040ab07705800c05703a5b707a05d0283560621b301105b00b98706f4b101f4a901949f01e49d0310af0037f00009db16e0004671b01ae0b003a0d21ac0121ab0d11a90c31a70c81b301198706f0005b71b01ae07a04356101715200100800800302315904e15504d0050795630b32a207c15708b3ff1515f71527460814520bb3f90ca5f110474006e44c0fa5a20e159c15640905660105575002145c0355ac0fb1a80121ad0771a70861ab07a15b0593f31636e716241002241201b44702920400705800c20301005d02859711220701305703a60a01d60801515d00200700a9330053000183560622010741ff0731fd0721fb0711b301105b00b98706f4ba00d4b80094b101f4a707f4a105e2090067f00009db16e0005b64671b01ae0b00ab0770aa54e0e200400800302300901741201b41002220400720301060a01d60801520701356304a56004400700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80092090067f00009db16e0003fe1570b00ab08b00800302300910200503356304a55910155008015607c2a31723f51763f90ca5f110474006e44c0fa59c0db40905640105841201b4100226010555f909120400775002174802073c05020301045c03545404144807b20701360a01d6080155ac0af5a409359806600700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b101f4a90194a105e2090067f00009db16e0004671a715a0b00ab05c05908600115904515502f5610171530600080080030230050795630b315d00200700a9330053000180004134114083f82a215a15607c0ff1580011550c915306355907915d0029330053000180004083f815a15600507902175105545c1036000566fc0524080790040080090175600455580ff1580d40030235630b315707a3fb0b65f30f474207e44e16f41201b41002220400720301020701360a01d60801515b05915d00200700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b101f4a30392090067f00009db16e0004673f21ab0b00ab05c05907a0ae54a08b00400800302300901741201b41002220400720301060a01d60801520701356304a56004400700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80092090067f00009db16e0003fa1570b00ab07a00800302300509000910256304a55c0ba55910115602a40716140307a40d0b76051535ff1605fb15f75405d46015474e06d45a0bd74a06c45617040905641201b41002260105520400775002120301045c03520701360a01d6080155b00945ac0545aa06800700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b503f4b101f4af06b4ab02e2090067f00009db16e0004671ad15a0b00ab05c0590770f254315e0080612a304f9330053000180003f215b05900115904515502f1530435610170080b415d00200700a93300530001800041341140840640215a15602a1f53f307d5eb1f46e60fc73a02630001835606249b00e7f00009db16e0005964472050ab0590290cf1af0be5d506948404077805c0aa0040ad02773a02644602a0b10285971123560624d801a49b00e0af0037f00009db16e0001b005d02800115b05715904915703e15504815303d58103c0020080050370090474310362040072030872070ec6290305ea0256d01712ad00f15d00200700a9330053000182010741ff0731fd0721fb0714d801a49b00e2090067f00009db16e0001b00b105d02800115b05715904915504815303d58103c0020080050376d01712ad00f15d00200700a93301800904743103620409c1570a46290300b00284d801a7f00009db16e0003000180cf1af0be5d506948404077805c0aa0040ad02773a02644602a5971121b10a305c0283560624d801a49b00e0af0037f00009db16e0003000b00280b21ac0121a91f32f60292f90a62fb0b02fd0b11a70864781f24701f105800c0570a076c1f07641ef2040072030106080150aa0040ad0771ab0a51af0d52ff0591b10a3207013356062,
0x146309945502005d02875709874902b5b40b85a405315b0612ad00f00700a93300530001835606205b00b98706f4b70854a90197f00009db16e00060b2a22061b01ab0ad00802e2057040f841002220400720301060801c7590163000183560622010741ff0731fd0721fb0714b80092090067f00009db16e0005b54642060ad0570390df45f0c24530814510b944f07e45b20445920345720215305155103300400800302e7530c17470c07450f974309d44d06e7410c55ab2015a92005a71ff40f09a40d0834010644100387030cc7010846f504670402405600c05904146309946105d45502044b09605d02875709875508274902b73f0755b21665b01055a405300700a93300530001835606205b00b98706f4b70854b503f4b30bf4a90194a707f4a508c4a30394a105e49f01e7f00009db16e0004652a21b01ab1560ad00802e00115508d15305155109b1590a16a00ce2a60142a902e2a50352ab05a15b0616b005b2ad00f15d00293300530001800041140e40c4002a215600800302e0d315800115708015508d15305155109b6a01fe15d0029330053000180004002a515a00800303516515400115308f55d09755f0cb1591076ae1086ac0cd15d00293300530001800040e40c2a915a15600800302e02470503846401641105b75801c6b105a6090102aa0142020072a90cd20501b6ad0974130230020082a70920091020050902a509f55910140905240d0836fd06570108405600c0590352a305f56304a55c0ba15602a5b00945ac05446105d45d02105d0287550827510322ad00f00700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4b80094b503f4b101f2090067f00009db16e00060b2061b01ad0ad02a01700807856004315200115904e15504d2a202a41003870402446401675801c60901020200720507715b07a4070ac4030ad6fb0ab6f70e545b06d45706c5aa0685a609e74f09574b0765ef04c4090526fd06505600c05903545d02105d0285ac0547510325eb08e15d0029330053000183560622010741ff0731fd0721fb07105b00b98706f4b80094b101f4af06b4ab02e49f01e49b00e2090067f00009db16e00060b2061b01ad1560ad02a0142a91072a70a115809c4050a82a50a06f908a2ab05a6b005b0020080050860091fd4590c741302a74d0c640f09a7030cc5b21555a81375630b315b07a4070ac4030ad41003840d0834090526fb0ab6f70e57040247010846fd06505600c05903546309946105d45d02145b06d45706c75709875508275103274f09574b07605d0285b00945ac0545aa0685a609e2ad00f15d00200700a93300530001835606205b00b98706f4b70854b503f4b101f4af06b4ad0c44ab02e7f00009db16e0004652a21b01ad1560ad02a1fc6af0cb55e16515400115308f55d0976ac1fb2a60142a909c2ad00f15d00293300530001800040e40c4064042aa2a42a215a15815600309c0011550c91530635591066a81fa1590d315709f15d0029330053000180004082a515a0080030a013a1540011531f95571f85551f76a61326a40a915d0029330053000180004064042a915a15815600309c1262a80142a71252a51242ad00f9330053000180006932aa2a208b0121a90671af03b1ad0941ab1051a71645a50465b40345b108405600c0590a77000836f406440c09040003355c08f5500511520df46105d45f0c245b06d4590c745706c4550204530814510b944f07e44d06e44b0967550827530c174f09574d0c674b07674902b7470c07450f974309d7410c573f07505d0289330053000183560621b301105b00b98706f4b503f4b30bf4af06b4ad0c44ab02e4a90194a707f4a508c4a30394a105e49f01e7f00009db16e0004654082a21b00ad0080050860eb5531f60080612a304f93300530001800040215b07a0121ad0541ab0531a90671a70661af03b5ad0355a504159907b5b410005800c05d0280570241b111746401645d02145502044905044702675801c75103274902b73d07073b0270ac0040ab01560902270503841102a15b0593f307d0b102541201b3000183560621b301105b00b98706f4b80094b101f4a901949d03149b00e0af0037f00009db16e00060b5ee5ea408406,
0x10342040074640162030107580426080150aa0040ad0125b503b2070131ae01105d02859711215d00200700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4d801a4ba00d4b80092090060af0037f00009db16e00041140e4084001b00b000d0140090f741201b4300f62040072030102070136280f560a01d60801558003e3560622010741ff0731fd0721fb0714d801a4ba00d4b80092090067f00009db16e0004001570b00ab01406e44c13b7411046ec0de5f00ca3000183560624a105e7f00009db16e0003f92050ab05901703300400800302356304a55008000700a9330053000180004134001570080140430080122a304105600c05920c40d0b73f50a27040f820400720301060801c75901646501460514e5ed08805d0283000183560622010741ff0731fd0721fb07105b00b98706f4b80094b503f49d0312090067f00009db16e00041140e4084002061b00ad01220b70720a46602c4130f375a06a60b0123000183560624ba00d7f00009db16e0004082a22062050ad05700801200800302300503356304a55008015607c3f90ca5f120941002260801c7590164650345b503b1ae01115b0591b11174010584470263f307d0b10255f90ed73b0275eb08e41201b00700a9330053000183560624b80094a90194a105e49b00e7f00009db16e00060b4082a22062050ad05700801202470503841101446403940f09a7030cc4090526fd0654010646f504605600c0590fe5b41575b22085ac0fb5a406759a0fd1a801244b0961ab02e1ad02a1a705473f07546309945d02145502060a06a75709875103274902b0ac0040ab02d75b02c46703a20701305d0283000183560621b301105b00b98706f4ba00d4b70854b101f4a901949f01e0af0037f00009db16e0001b01ae0b00110d60080785440d715200115b04f15705f3f404115904e15504d2a201415d00293300530001800046541140e4084001b00ad01420715a00115904515704415502f55e20656101715306000801415d00293300530001800046541140e4084002a21b00ad0140142a916a2a70ce6a91066a109b55806355005115200115504c15905315705d2ab05a6b005b2a503500200800508615b0612ad00f15d00200700a93300530001800046541140e4084002a21b00ad0080141086af0cb2a80142a709255e1672ad00f93300530001800040e2aa2a42a215700800305d0976ac0cd55c0ba2a80142a709215605415504c2ab05a6b005b2a503500200800508615b06100904340d0832a30413f512870108446105d6e91294090524010644100386fd0656f504670402446403905600c05907b7550825b415c5b01645ac0af5a409359806645d02145502044905075103274902b73d07005d0282ad00f00700a93300530001835606205b00b98706f4b503f4b101f4a901949d0317f00009db16e0002061b01a70ad05408f55d0976ac0cd2a80142a70ce6a109b5500511520011590532a503515b0612ab05a0090436b005b2ad00f15d00293300530001800041140c4002a21561540030541072a80142a70a12ad00f9330053000180002aa2a42a21590080530c95591066a816a2a80142a70ce6a109b55008d2ad00f9330053000180004084002aa2a42a215500304c16955c16815a00115904515704415502f56101715306015d00293300530001800041140c2a200904304356101700807815200115b04f15904e15705f15504d15d0029330053000180004113f42a304102446403905600c05904170503841101700807856004315200115b04f15904e15705f15504d2a202e5b40b85a405345502005d02874902b15d00293300530001835606205b00b98706f4a90197f00009db16e00060b2061b01ab0ad02e00115904515704415502f15b16956101755c16815306000802e40d0837010845b010541003870402446403905600c05904146105d4550205b40b85a405305d02875508274902b15d00293300530001835606205b00b98706f4b503f4a90197f00009db16e00060b2a22061b01ab0ad02e0142ab05a2a91082a50356b005b6af0cb0020080050332a709255e16755008015602e40f09a7030cc5b21664100384010647040246f504646403905600c059041,
0x100115b05715904915703e15504815303d58103c0020080050374312185d506948400000916d05c0891b00096d01712ad00f15d00200700a93300530001898706f0000000072070ec20304b35316c0b000020500b77904005c0891b00093000183560622010741ff0731fd0721fb07198706f2090069db16e0004840001153f42170040080032165982153f211744905044702673d07073b0270ac0040ab05c20701320500b77904069300c00916d05c0891b000900700a93300530001835606298706f4d801a49d03149b00e0af0037f00009db16e0004840b000008b2ab1272a321400069300c07d5eb08e3f211744702673b0270ac0040b10306280364302135d42120ab05c77904005c0891b000930001835606298706f4d801a49b00e0af0037f00009db16e00048420500b00115b05715904915703e15504815303d58103c00200800904700503743103620400720714544714705600c05921120304b35316c7790404850105ea0256290300b000905d0285d400d5971126d01712ad00f15d00200700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4d801a49b00e2090067f00009db16e0001b000900115b05715904915703e15504815303d58103c0020080050370090474310362040072030872071466290305ea0256d01712ad00f15d00200700a9330053000182010741ff0731fd0721fb0714d801a49b00e2090067f00009db16e0004850b10100cf1af0be0005d41b000d00720301020505860801c5f90ed0ac0040ab04275901646503405600c0590a74550206f406474901540000d40901240f0174100145b503b05d0282070131ae0113000183560622010741ff0731fd0721fb07105b00b98706f4b80094a90192090060af0037f00009db16e0001b00b00090915f80582040072030106080150aa0040ad02b2070133560622010741ff0731fd0721fb0714b80094a90192090060af0037f00009db16e0007494010b001516b6072102040072030106080150aa0040ad09875609946220f70209a05800c0570344640167580172070133000183560622010741ff0731fd0721fb07105b00b98706f4b80094b70852090060af0037f00009db16e0005b440f0b005c01720e60616b20400720301060801c0ac0042070130ab0423560622010741ff0731fd0721fb0714b80094b70852090060af0037f00009db16e00075840f0b001702220400720301060801c0ac0040ab0427590164650147050382070133000183560622010741ff0731fd0721fb0714b80092090060af0037f00009db16e0005b44100b005c01410005800c05703405b00b98706f0007045b446505c01402145c10375103205800c05703446401675801c0ac0040ab0156090102020072050566010126fc0522070133000183560622010741ff0731fd0721fb07105b00b98706f4b80094b101f2090060af0037f00009db16e0005b44090b005c01205575002145c10305800c0570344640167580420aa0040ad20d35606205b00b98706f4b80094b101f0af0037f00009db16e0006fd6015b40b005c0120f758003d15200115904e15504d0080080030230050792a207c5630b315b0593f31636e71623f901741201b4300f64470291570146280f560a01d05800c057]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294934528 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294934528) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294934528 12 c_Sw_m5s3_4294934528 (by decide +kernel)

theorem lb_m5s3_4294934528 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294934528 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294934528 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294934528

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

def f_2 (x : Fin 5 → Bool) : Bool := (4293951488 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4293951488

def f_3 (x : Fin 5 → Bool) : Bool := (4294934528 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294934528

def f_1 (x : Fin 6 → Bool) : Bool := (18446744007271776256 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨2, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨2, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (15 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (15 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4293953536 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4293953536

def f_4 (x : Fin 6 → Bool) : Bool := (18446744007280689152 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨2, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ false ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938458754897367100177776640 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_4 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (27 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (19 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98838__k8

theorem PEqualNP.Outside.V_meta_98838__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458754897367100177776640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458754897367100177776640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98838__k8.upper, PEqualNP.Outside.V_meta_98838__k8.lower_0⟩
