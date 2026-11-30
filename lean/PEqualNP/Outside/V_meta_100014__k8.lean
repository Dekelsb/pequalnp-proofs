import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100014__k8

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

def f_m5s3_2827526144 (x : Fin 5 → Bool) : Bool := (2827526144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_2827526144 : List ℕ := [0x10000000000000000007a4dc0000000000000000000000000000000794e80000000000000000000000000000000774fc000000000000000002472290c823e00a250e8541a0000a4bc7b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bac200000000000000000000d000000000000000000000000000000000000000000000000000003680000a300000000000000000000000000000000000000000000064b972200650000000000000000000000000000000000cd800000000001cc00cb80000000000000000000001a500000000000000000000000000000000cd54a752800000000096000000000000000000001280140000000000009680000000000000000000000000000000000000000000000001a700000000000000000000000000000000000000000aa000000000007d00000000000000000000000000000000dc000000000000000000000000000000000000000000000000000000d6000000000000000000000000097000001e001f0f600000000000000000000000000000000034600000000000000000000c180000000000000000000001530000000000000000000000000000000000000000000123d0000079000000000000000000000000000000000000000000000000000000000000000000000000000009c000000000005a000000000000009f000000000000000000000000000000000000cd0000000000000000000007a00000000000da8000000c100000004f00000000000058000000000007c8000000c08000000002740000000027a000000000002200001291195c30170b054220098800000000000000000001c584c6392b00000001905463bac000000000000000000000000000000076000000000000000000000000000000e2ad000015200000000000000000000000000175000000000000000000000000000000000000d8800000000000000000000000000001a873c520d0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f74000000000000000000000000000000000000000000000000000000000000000005691eac6bb5966000000000000000000000000000000000000000000000000000000000000000006d0016a0000000000000000000000003160000188fa000000000000000000000000000000000172000000251279349648004aa5126924880000b6309800000000000000000000000000000000000017a00cf0000000000000000001740000b30000000000000000001e00000ce8000000000000000000000000000000000000000000670031cccb88000000000000000000000000d2000000000000000000000014b0000000000000000000022d146fa48000000000000000000000000000000000000000000001db1a0017000000000000000000000000000000000000000000000000c600550000000b8000000000000003a390000000005bc00000000000007800354cd3419c8cc51907c161c040105407,
0x100000000000001d57c000000000000000000000000000000036000000000000000000000000000090000030a0098000e07500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016852a98000000000000000000000000000000000000000000000000000000000000000b0006f290e9730000000000000000000000000000000000000000000000000000000000000000000000000000150f39c000000000000000000000000000000000029bc67600000000000000000000000000000000035eed9f0000000838000000004763c000000000d52c90400000000000006e944fe000000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000a0000000000000000000000000000000000000000000000b20000000000000000000000000000000000000000000000000000000000000890000320000000142000000000000000000000000000000000001a200000000000000000000000014c000000000000000000000000000000000000001200000ca000000036288000000000000000000000000000000000000000000000000000000000000002dc80c7b8c719c0000000000000000000000000000000000000000000000000000000000000000000000000064c9ef600000000000000016c00000000000000000017e980000000000000005ac000000000000000001de00000000024000fc0196000f8000000574000000000000000000980000000000089c440000000d80000000000000000000000000000000000000000002e000000000000000000000000000000000000000001cccc00008c8000000000000000000000000000000000002bc000000002fa00000000000000000000000000000d70000000000000000000000000000000000000000000000800000bdc52257a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016800008c00001100000000000000000000000000000000000000000000000000000000000000000000000000eb6c00000030800005f00000000000000000000000000000000000000000000000000000000000000000000002e4d80000000000000000000000000000000000000000184e400000000000000000000000000000000000000005d4f00000000000000858000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d000000000000000000000000000000007acd2ce00000000000000000000000000000006cc0195000000000000000000000000000000000000000000000000000000000000000003ec00d9b28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b52c6c8000058c0000000000000000000000000000000000000000000000000000000000583870d627037c0000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c480000000000000000000000000000000000000000000000000000000000000064b1000000000000000000000000000000000000000000000000000000000000000187000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000958b6b6000054400000000000000000000000000000000053e9acb8d000000000000000000000671b8e30d82c05f884000000000000000000010f00000010e000021a008600000000000000000019508854321d1157ab0000155bcde2ef7600002c000afd78000000000000024d228f46a2b4d1cd2679a9186946b41a3168ac5c046b0040c86c40500c0000810c43629000020a1002834016d830040040000002800000000000000005000000000000000000000001f80000000000000000000027000000000000000000000000077000000000000000000006ac000000000000000000000000018000000000000000000019f000000000b900000000054000000000000000000001010600001000000000000000000000000000000000000000004c0108000013000003fc0000000000000cc0000000000d00000000012e00003f8440000000009600001fa3b00001f80984802144a00000000000002b800000000000408dcbe00004a800000000000001a8000000000000000000000000000000000000016fa800000000000000000000000000000318003c00000000000000000000000000000002fe0000001cfa90000000000000000000000000000000001ad00000000000000000000000012c00003000000000341900000000000000000000000000000003420000000000000000017e000000000000000000000000152000000000000000000000000000b4800000022838000000000000000000000000000000000000000000000000000000000000000000000099b04200000000000000009c00000000000000000000000000000000000000664000000000000000001765600000000000000009b000000000000000000558ac000000000000000268000000000000000001326400000000f820000047000000132000000000000000000005640000001780000001340000000025e00003a000000000000000000000000000000000000364e900000000000000000000000000000000b6ae9a8000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_2827526144 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_2827526144

def c_Sw_m5s3_2827526144 : List ℕ := [0x11004101522a30ff15b0fe2ab0656081513f205641801d40c01161001860400d0aa0030b11502ad00f15d00400700c93300120400a0ad0462070bf2030172010161ff0151fd0141fb0104c00054b814f4b400b49b0082090090af0027f00009db0fb0005eb35403d03e00400600303d00914e5430670006923f32a615700603d04700806955c0891560071551011530ca69314d15d00400700c2a30ff15908d00093240d3f32a72a415a10214c00800600503e00303d5430660006923f32a415500610114b56014a00808c1540071530ca69314915708b15d00400700c1590d10009324113f32a52a215a1000ca00800600503e00303d5430450006923f32a21530060ca14855d0470080d01520071550cf15706815d0041590ce00093240d3f32a315a0ff1472a801e2a71462a51452a31442ad00f0009322aa15b0fe0880080485680cd15a0071571001530fe1550ff15906515d00493300120400a2070bf2030172010161ff0151fd0141fb0102090099db0fb0005eb4192ab06500d0aa0036050110b102c40d04700800600503e00303d69306500700c3f205693300120400a0ad0462070bf2030172010161ff0151fd0141fb01055c08a5430cc4b400b49b0082090090af0027f00009db0fb0005eb2ab15906500d0aa0036050110b102c40d04700800600503e00303d00700c3f205693300120400a6930650ad0462070bf2030172010161ff0151fd0141fb01055c0895430674b400b49b0082090090af0027f00009db0fb0005eb2ab1571000180aa00361101d0b102c41908800800600503e00303d00700c3f205693300120400a0ad0462070bf2030172010161ff0151fd0141fb0106930655680cb5430664c000549b0082090090af0027f00009db0fb0005eb2ab1550ff00600503e00303d00700c0090ca3f20569330012a30c920400a6a50c86930652070bf2030172010161ff0151fd0141fb0105430452090099db0fb0005eb2ab1530fe1432aa01e2a91422a71412a51402a313f0006d02ac0fd13e6e813d3f513c44813b5ed0633560be49d03a7f00009db0fb00073d3012050ab0570fc13a6ed13944c1383f902b5f102a3560be4a10217f00009db0fb0007413012050ab0570c41376f11364501353fd03c5f50553560be4a50337f00009db0fb0007453012050ab0570c313471913347813242505461d03b3560be4cd0267f00009db0fb00076d3012050ab0570c21315d413005c0649870420004854313011b10c00312f70872f90862fb0852fd0842ff0833010641b001b1a90821a70815bd12f1af0c71ad0531ab0c65d112e46d12d48112c0580290570bf61112b05d12a6251294461280b00323560be3030301b301a05b0289870424d40274c00057f00009db0fb0005eb2070bf1271ae01b1ad1261ab1251a91241a71231b10643000312ff1222fd1212fb1202f911f2f711e59611d6e611c3030301b301a98704200044705c0570bf0c434b0be34d0bf34f0c03510c235311b35511a2061199870423590c39db0fb0003560be00a2030172010161ff0151fd0141fb0105ea00e0b00030ad0c576c1180ab0447551173520c43551163510ff34f0fe34d0fd34b0fc3571152071142050019320424cd0264b400b49b0083590c32090090af0027f00009db0fb00098704200a2030172010161ff0151fd0141fb0105ea00e0b00030ab0197611132050010ad0259320422070c274c0c14c00054ad01249b0082090090af0027f00009db0fb0009873510ff00a2030172010161ff0151fd0141fb0105ea00e0b00030ad0807761120ab0197611112050019320422070c04d70134c000549b0082090090af0027f00009db0fb00098734f0fe00a2030172010161ff0151fd0141fb0105ea00e0b00030ad0807761100ab04475510f2050019320422070bf4d70134b400b49b0082090090af0027f00009db0fb00098734d0fd0030ab0630b100e5ec0435eb0101fa00a20310e20110d1ff10c1fd10b73c10a2050010ad0259320422070be74c0bd4ad01249d03a49b0082090090af0027f00009db0fb00098734b0fc1097ef1087ed10744610640407f00610505a1047f100849a1039320429861020ae1017f31007eb0ff7e90fe7e70fd7e50fc7e30fb0009db0fb,
0x13560be3030309870424d70134c80764c00054bb1714ab0974a309649f09549d03a2090090af0027f00009db0fb0004581ad05c05708508a15800715708915b0cd1550cb15317055d04756908800041940d15c0090470482aa0fe15a00715716f15516e00916d93316c54b16b54716a15907515302d5550370004124043fa3f615c00508f16940c0116041687011677550593560be4b400b7f00009db0fb0005b14603012050ad0570870060030400050586d00fd5800902ad00f15d00400902c43104a93300120400a2070bf2030172010161ff0151fd0141fb01000707f6290495ea00e4d803f49b0082090097f00009db0fb00040435235034e34c34a0b10860060030400050586d00fd5800902ad00f15d00400700c00902c43104a93300120400a2070bf2030172010161ff0151fd0141fb0106290495ea00e0b00030ad0c576c0384780ad7181660ab01976101f46d0745c80ac5bd0723560be4d803f4cd0264c000549b0082090090af0027f00009db0fb0003502ff1ad05c05708502905d04c0570740590735d00535bd0725a80ab1ac08447903876d03b61c05442404f57416545901c45105b44d02f48003546c01f74d04174505574102a7740347600190aa0030ad0aa5fc04d5f403c5f002b4040373fc04e3f802e55402d54c0a95480713560be05b0289870424d40274cd0264c00054ad0124a50334a10210af0027f00009db0fb0003002051b01a81530b000508401b1ab0d91af0701a70a85a10a75c905a0580290570832fd08046c01f76001905d0563560be1b301a05b0289870424c00057f00009db0fb00047845845044c3001b01ac1a80ab0841642fa0312ff1632f91622f70641af0a670c06f5b00a57000a446c01f4600597600197540443560be3030309870424c00054b400b7f00009db0fb0003002fc1ac0ab0570831616f90a305802905706f70d0d805b02898704200046d4582fd05c0800d02a201e2a716015200715506e2a906d2ab06c2a50a22ad00f15d00455c0a16b80a06ac06b00093241940d15a15815600800306515f1aa01b1a915e1a715d1b105705d0561b301a9870420002f71ae1ac0640643000312f70872f90862fb0852fd0842ff0833030309870420001b105c0570060030400050584310c048415c77815b00915a0aa0030ad0576d00fd5800902ad00f15d00400700c93306a3000312f70872f90862fb0852fd0842ff0831b001b1af0c61ab08f1a90801a70650b100e5eb0563560be3030301b301a9870424d803f49b0080af0027f00009db0fb0001ac05d0561595a805740504d20400a20703220309f45901c20109e1ff09d1fd09c1fb0430b100e62703674d0255fd0d75fb09b5f309a5ef0995ed0983560be4d70134ad0124ab0974a309649f09549d03a49b0082090097f00009db0fb0005ea1b10ad05d05709415a00715909315709215509115309000058015c0900c75d104c4800357740340aa0030ad02574c01c4580575a908e3560be4d40274ad0120af0027f00009db0fb0001af0b005d0c60c65d104c4800357740340aa0030ad02574c01c4580575a90d63560be4d40274ad0120af0027f00009db0fb0001ab0b005d08f08f46c01f7600190aa0030ad02574c01c4580575bc0825a90d53560be4c00054ad0120af0027f00009db0fb0001a90b005d08015848304b7770805d31570ac0030ab01976101f46d08f5bc0813560be4d70134c00050af0027f00009db0fb0001a70b005d06500715b0941590931570921550911530905810400020060050d443104a6d00fd00902c6290492ad00f15d00400700c0b002093300120400a2070bf35403d2030172010161ff0151fd0141fb0104d803f2090097f00009db0fb0005eb1ac05d05600715b0941590931570921550911530905810400020060050d46d00fd2ad00f15d00400700c43104a00902c93300120400a2070bf2030172010161ff0151fd0141fb0106290495ea00e0b00030ab0190ad02576101f74c01c46d08f45805705c1562fe0312fd1552f71545bc0d35a908e3560be3030309870424d803f4c00054ad01249b0082090090af0027f00009db0fb0003002fa2f81af03e0470080d255c08a1580071551011530ca15703d6931532a801e2a71022a5,
0x103e15b0400090471b105745901c41801d40c01105d05615d00474d04161001860400d1ad03f0b102c9330015fc04d3560be1b301a9870424cd0264c00054b400b4ad0127f00009db0fb0004052050ab0590050300482aa0fe00093215b00804001e2a906d2ab0c82a71906b818f6a418e2ad00f2a508b2a306856918d55518c00093241940515700503e0e11ae01b1ab18b5d305d48304b77705e1a707c59d05244d02f74102a1b10575f002b05d0563f802e6260241ad03f42e0501a903057e05f5480393560be1b301a9870424d70134a10217f00009db0fb0003002051550ab0590050310482aa0fe15a0071590b515706057f05042f02462705e77604b48205d5d20e315503915307154902e3f902b5f102a00904774002f15d00441801d40c01144c05293300161001860400d59c0613560be4d70134c00054b400b4a10217f00009db0fb0003002051a90ab0590050300482aa0fe15a00715706015503957f05054902e42f0243f902b62705e5f102a77604b74002f48205d44c0525d20e359c0611a801b1af0301a70b25a907345901c74d0251b105700904741801d40c01105d05615d00415907515302d61001860400d1ad03f9330016a50e25550373560be1b301a9870424d70134c00054b400b4a10217f00009db0fb0004042051aa0ab0590050250af40403730008455402d15200715b0fe2ab0516cf0dc1a906159d18a15706015505f15905c57f05057504f42f02442505462705e61d03b1b10576f90a377604b76c03805d05645901c15d00448205d47805a1ad03f0b102c74d0259330015d20e15c80703560be4d70134cd0267f00009db0fb0006a42051af0ab0590050300482aa0fe15a00715706215503954d04e54902e3fd03c3f902b5f50555f102a74405b74002f4500a744c0525a00b459c07c1a601b1af08e1a90d55a80251ab1895bc0304580da15907515302d1b105700904755503746c01f41801d40c01105d0565eb03d15d00440504d76001961001860400d1ad03f3550200b102c9330015fd0413560be1b301a9870424c00054b400b4ad0124a50334a10217f00009db0fb00074d2050ab05900502500715503915302d54902e55503700400600306515b1881591871571863f902b5f102a74002f44c05259c0611a801b1af03e3010e02fb0df2f90de00904715d00441801d40c01193300120400a1fb0b320107b1ff07a2030791fd0785fd04161001860400d0aa0030ad02500707f6f80dd2070321b10570b100e74c01c05d0561a70b23560be1b301a9870424c00054b400b4ad0124a102149b0082090090af0027f00009db0fb0005ea5a84594041ac1aa0590250312ff1852fd0d83010e02fb0df2f90de6f80dd5a90d62f706470c1841aa01b1af0d31a90821a70811b105705d0563030301b301a9870420005bc46d4594041ac05903000715b0fe15706015505f2ab05157f0506cf0dc42f02462705e77604b48205d5d218315302d55503740504d5fd04174c01c4580735a80ab15905c57504f42505461d03b76c03847805a05802905707205d04c48003515d0047740349330015d00535c80ac3560be05b0289870424d70134d40274cd0264ad0127f00009db0fb0002051ad0ab00503f04000200600505843104a6d00fd58009000902c6290492ad00f15d00400700c9330014d803f7f00009db0fb0002050b102c0060030400050586d00fd5800902ad00f15d00400700c43104a00902c93300120400a2070bf2030172010161ff0151fd0141fb0106290495ea00e0b00030ab01976101f46d0740ad02574c01c4580855bd0723560be4d803f4c00054ad01249b0082090090af0027f00009db0fb0001ad05c05707201e2a70692a306815606515b0fe2ab06c2a50a21590772a906d6ac06b5700b16b80a000200600508f4131823fb1813f718000904741801d61017f4200db61817e40c0b07000a446008760b17d20400a20309f20109e1ff09d1fd09c1fb0436270365fb09b5f309a5ef0995ed0980ac0032070320b108634f17c2ad00f15d00400700c4050af93306a3000312ff0857690ae47517b35317a34d1793510c134b0bd2fd1782fb1772f91762f71755c51745b01736f91720ab01976101f46d0745bd0725a80ab74d0da,
0x100a20109e1ff09d1fd09c6270365fb09b5f309a5ef0991fb0435ed0982070320b100e5eb0462050013560be4d70134ab0974a309649f09549d03a49b0082090097f00009db0fb0000ad00f0223f20235eb03d5431a90080409330013550200b102c15a00f9db0fb00020500107e42f0246ce0516270360ac0030ab1a82aa01e6190db2a90d22a708d2a50d157e0b54210b10020060090235430cc57107715800715501115301d2ad00f0050252a303015702b3f302215d00400700c5eb03d9330013550200b102c4d70134c80760af0027f00009db0fb00020515a00f0bb2a801e2ab0516cf07e42f0246270360ac0030ab1a76211a62a70692a508b57e0604290f72a303000200615b0400090235430673f30225eb03d2ad00f00700c3550200b102c0050259330015790bc4d70134d007d0af0027f00009db0fb00020515702b0f62a601e2ab0512a90bb6cf07e42f0246270360ac0030ab00d60501140d0a12a508c57e05f55d06e0020060090235430663f30225eb03d2ad00f00700c3550200b102c0050259330014d70134b400b0af0027f00009db0fb0002a22051550110aa5f002b0ac0030ab00d60501140d06b3f81a56ad0a26981a42a401d2ab02d5641a35480710020060090235430453f30225eb03d00700c3550200b102c0050259330014b400b4a10210af0027f00009db0fb0002a220515301d1a24141a160d1a06b419f0ac0030ab00d60501140d06b6ad06c0b102c4bd19e4b400b0af0027f00009db0fb0005652ab20500302d01d41906540c01161001860400d0aa0030ad0312a90371570bc57819d15907757019c55402d00200615b0400090233f30225eb03d00700c3550200b102c0050259330015430454c00054b400b0af0027f00009db0fb0002aa2a42a220515301d0d75fc04d0ac0030ab01861101d4190a040419b6b906d6a40e40b102c4c00054ad0120af0027f00009db0fb0005552a920500303702300806954306715600715503715303169e19a69c0e53ff1993fd03c15908d2a601e2a303015b0fe5f71985f50ba2ad00f15d0043f30229330015eb0464a71974a503349b0087f00009db0fb0002aa2a82a42050ad03101e2ab0512a90bb2a70f66cf07e42f0246270360ac0030ab00d60501140d0a12a303000200615b0400090233f30225eb03d2ad00f00700c3550200b102c00502593300157e05f55d06e5430664d70134b400b0af0027f00009db0fb00069f3fe2a42051550370f554c0a90020060090233f30225eb03d00700c3550200b102c0050259330015430459db0fb00069d3fc2a220515303106541801d40c01161001860400d0aa0030ad0ba5f403c3fc0f500200600902354c0a95430451520071590ce1570681550cf69c1963f30225eb03d15d00400700c3550200b102c0050259330014c00054b400b4a50330af0027f00009db0fb0002a320515a03005057e0b515800715706215503915307154d04e54902e42f0243fd03c3f902b6270365f50ba5f10aa0ac0030ab02515b0400090235431953f30225eb03d15d0043550200b102c9330014d70134a50334a10210af0027f00009db0fb0002050050250c276c0384780ad7180f442404f57405c15800715706254d04e3fd0f36f10f245105b7450c315503954902e3f90f16ed0f044d02f7410c41530ef5450ee3f50ed6e90ec4490b973d0fc3000832fd1945c80a85a00b459c07c5980b81a601b1af0a61ab0eb1a90ea5b00a57140e95cc0e85d00e70560291b105705d0561ad03f05902515b04000904715d00448003547c0b74740ae41801d46005940c0119330017740347700b67680e661001875404460400d3560be1b301a05b0289870424d40274d007d4c80764c00054b400b7f00009db0fb0002050ab0050251936ad06c2aa01e2a70e569d1922a508c55d06e15400715706254d04e3fd03c5f505574405b4500a72a30c91590755a00d92a90e46a50e215302d5550371aa02540503015b04000904741801d40c0112ad00f15d00461001860400d9330013560be4c00054b400b4a50337f00009db0fb0002050ab05900502505461d03b76c03847805a5c80701ae01b1ab19142404f57405c1580071530841550311a90301a70b23010af5a90736f90a3157,
0x100715706215905c1550391530ef54d04e57504f54902e5450ee0040060030154250f43fd0f33f90f13f50ed15b0407190ad6f10f26ed0f06e90ec0090475c80a85a00b459c07c5980b815d00400700c1a601b93306a4180fa40c0b01af0a61ab0eb1a90ea30008370c06f5b00a55cc0e85d00e71ad0727000130560290590112fd0801b105705d01447903845901c45105b44d02f4490b976d03b74d04174505574102a73d06361c0f95fc0b35f41b45f00f85ec0431fa00a48003547c0b746c01f20107b1ff07a4600592030791fd0787740347700b676001961001875404460400d0aa0032070320b100e5eb0100ad00f2050013560be1b301a05b0289870424d40274d007d4cd0264c00054b400b4ad0124a50334a102149d03a49b0082090090af0027f00009db0fb0000000651590771570bc5700b15780f715b04000904715d0044281b34201b293306a4180fa40c0b030008370c06f7140e971c1b11ad0727000130560290590112fd0801b105705d01445901c74d0415fc0b31fa00a47c0b74740ae46c01f20107b1ff07a2030791fd0787700b67680e676001961001860400d0aa0032070320b100e5eb0100ad00f2050013560be05b0289870424d007d4c80764c00054b400b4ad01249b0082090090af0027f00009db0fb0000030150531ac0565d104c4800357740340aa0030b100e5eb0100ad00f3560be4d402749b0080af0027f00009db0fb00005d0140531ac0565d104c05c0290570a44800354600597740347540440aa0030b100e5eb0100ad00f3560be05b0289870424d40274b400b49b0080af0027f00009db0fb0007000580131b01aa01b1a90611af0701ad0ac5c11af59d0525c905a1a70b85991ae4790384711ad44d02f4490b976d03b7651ac74102a73d06361c0f96141ab5f00f85ec0431fa00a20107b1ff07a2030791fd07861001860400d0aa0032070320b100e5eb0100ad00f2050013560be1b301a9870424cd0264c51aa4c00054b400b4a102149d03a49b0082090090af0027f00009db0fb0001b00590110bf20600a2030172010161ff0151fd0141fb0102050012090099db0fb0005eb01009f202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_2827526144 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_2827526144) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_2827526144 12 c_Sw_m5s3_2827526144 (by decide +kernel)

theorem lb_m5s3_2827526144 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_2827526144 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_2827526144 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_2827526144

def f_m5s3_2861080576 (x : Fin 5 → Bool) : Bool := (2861080576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_2861080576 : List ℕ := [0x10000000000000000008fd600000d180000000000000000000000008ed680000000000000000000000006700000d45840000000000000000000000000000000b3596c963b1000e91850aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4d8000000000000000000006b800000000003180000000000000000000000000000000000000021800007d000000000000000000000000000000000000000000000000c8000029800000000000000000000000000000000000000000000000c400cd80000000000000000000000540000000000062c0000000000000d5000ed72b6da4000000000d2570000000000000000002f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a78000029001409e0000000000000000000000000000000001d4000000000008d00000002f800f600000000000000000171000000000000000000000000000000000000a7000001927000004d000000000000000000000000000000000000000000000000000000bf00000000000000000000050000000000003f80000005b000007a0000000000000000000000000000000000000000000000000000000000092000000000004d80000003080000003c800000000000ac000000000001c0000000300000000001e0000000002be0000000000000000014a2599c2e160a8ec2400a9000000000000000000001b2a7901bc0000000000000002d400000000000000000000000000000005a00000000000000000000000000000000000065c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178d0ca2ee020000000000000000000000003420000001ac00000000000000000000000014a000000000000000000000000000000000000ba74e59d000000000000000000000000000000000000000000000000000000000000032ad2834106e000000000000000000000000000000000000000000000000000000000040dfa95428005c00000000000000000000000000000003310600000000000000000000000000000000034c00000029348a3d1a8a006124d2491478000000d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077c4e258d00000000000000000000000000000000000000000000000000016a00000000000000000088bedf49f7b00000000000000000000000000000000000000000000062400003e00000000000000000000000000000000000000000000000000009080000000000000000000000006d000000000628000000000000000001dced5f240cae71203812140c00c3a05,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000c1000032200a880196d1000000000000000000000000000000022f1cab00000000000000000000000000000000000000000a40000000000000000000030c0000cc002a1842a8000000000000000000000000000000000000000000000000000000000000000020a008aa80ba8175800000000000000000000000000000000000000000000000000000000000000000b2000000088dcabe38000000000000000000000000000000038c6eb600000000000ce80000000000000000000001a7b0000000097800000000002884a000000100371680000000000000398035a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000d71000000000000000000000000000000360000000000000000003100000000016b000000000000000000000000000000000000002500000000000000212780000000000000000000000000000000000000000000000000000000000000000000001498b220000000000000000000000000000000000000000000000000000000000000000000000000021001230000000000000000000000000000000000820036c0000000000000c36140000000000000006a4000000000004c980f40000000f80000003240000000000000000004e00000028000000000000002c40000000000000000000000000000000000000000002c000000000000000000000000000000000000000000033c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40000c7cee750d00000000000000000000000000055d5000000000000000000000000000000000000000000028c00000000000000000000000000000000000000000009800009f8000139000000000000000000000000000000000000000000000000000000000000000000000000102f400000039001906e80000000000000000000000000000000000000000000000000000000000000000000000d3b0000000001c4ff00000000000000000000000000028d6400000000000009a00000000000000000037c0000d2d7800000000000000000000000000000000000000000067c0000000000000000014d0bd100000000000000000000000000000000000000000000000000000000000000000000000000000000000000008600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068000ca0000000000000000000000000008f5540000000000000000000000000000000000000000000000000000000000000000000639d4fc000060c0000000000000000000000000000000000000000005f6151684802100054a39a880c9e498800002dc00b8000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0260000000000000000000000000000000000000000000000000000000000000002fe970000000000000000000000000000000000000000000000000000000000001814d00000000000000000000000000000000000000000000000000000000000004c8000000000000000d200000008c8000000000000000000000000000000000a68d2ee00005bc0000000f00000005d97200005d40000005bad968a08000000000000000000006742a1b95c6e06f0d80000000000000000000138000000137000026c009a80000000000000000021910894522d0efeba31a0f7387c3950d36ac52f470bcde00000000000000003cd7ef278bf1f2f77a301f0f50059c7f3d9e4f8089c004acc6e60400800009508c261c000025a0a038180187970040022000004200000000000000015a00000000000000000000002b0000000000000000000000066800000000000000000000000000000000000000000000000000000000000000000000000034000000000000000000008c000000000168000000001dc0000000000000000000129060000128000000000000000000000000000bd80000000004000000000080000049c0000000000000000000000000440000000005800004983600000000025000024b5c00002480b98cca6668000000000000019058000000000236ace400000000000000000000578000000000000000000000000000000000000015c0000000000000000000000000000000000000067000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c00002040000000561f00000000000000000000000000000000008d0000000000000000310000000000000000000000145700000000000000000000052c00003500000001d0780000000000000000000000000000000000000000000000000005f0000000000000000190b847000000000000000041000000000000000000000000000000000000000000000000000000000a92c480000000000000000300000000000000000002d8e40000000000000708bc000000000000000000015d00000000f960000066000000153000000000000033c00000000000cd1153a00000000000000000000002cc00000000000000000000000000000000000000b2000000000000000000000000000cc8000000c10000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_2861080576 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_2861080576

def c_Sw_m5s3_2861080576 : List ℕ := [0x10017f00009db1230005eb35403c03c00400400303d00916d5430bd0006923f32a615700603c0930080bf55c0f915601715512b15312969316c15d0060070052a31281590f800093240d3f32a72a415a12c16b00800400503c00303d54308f0006923f32a415500612b16a56016900800400503c54308f15401715312900303d6931681570f715d0060070051590f60009324113f32a52a215a12a16700800400503c00303d5430640006923f32a215300612909300803e55c0f51520171551661570f415d0061590f300093240d3f32a315a12800d2ad0092a90f22a70be2a50f12a30f00009322aa15b1270040090ef00503c5680ee5430ed15a01715512815712915312715912a00303d69307515d0060070053f20669330032040082070df2030162010151ff0141fd03a1fb0112090079db1230005eb4192ab0750570aa0026290560b103343104900800400303d00503c0070053f20669330032040080ad0652070df2030162010151ff0141fd03a1fb0116930755800925430ec4d802149b00a2090070af0017f00009db1230005eb2ab15912a0570aa0026290560b103343104900800400303d00503c0070053f20669330032040086930750ad0652070df2030162010151ff0141fd03a1fb0115800915430bd4d802149b00a2090070af0017f00009db1230005eb2ab1571290570aa0026290560b103343104900800400303d00503c0070053f20669330032040086930750ad0652070df2030162010151ff0141fd03a1fb01158009054308f4d802149b00a2090070af0017f00009db1230005eb2ab1551280570aa0026290560b103343104900800400303d00503c0070053f20669330032040086930750ad0652070df2030162010151ff0141fd03a1fb01158008e5430644d802149b00a2090070af0017f00009db1230005eb2ab1531271652aa00d2a91642a71632a51622a31610006d02ac1261606e815f3f515e44815d5ed15c3560dd49d15b7f00009db12300073d3012050ab05712515a6ed15944c1583f90555f10383560dd4a101a7f00009db1230007413012050ab0571241576f01563fd0485f50474500eb3560dd4a50107f00009db1230007453012050ab0570e608d4050276f80ea5fd0464580bc3560dd4ad00f7f00009db12300074d3012050ab0570e51557091544681534150e960d08c3560dd4bd08b7f00009db12300075d3012050ab0570e41525d415105c0859870620004854313011b10e20232f70862f908a2fb0892fd0882ff0873010851b00131af0bb1a90ba5bd1501ad0b91ab0e81a70e75b114f46d14e46114d05801c0570df05d14c61114b60514a4461490b00323560dd3030221b301205b01b9870624c000c4b400b7f00009db1230005eb2070df0232f908a2fb0892fd0882ff0872f70863010851b00131af1481ad1471ab1461a91451a71445961433030221b301298706200044705c0570df0e634f0e23510e435314235514134d0df34b0dd2061409870623590e59db1230003560dd0082030162010151ff0141fb0111fd03b5ea00e0b00020ad04577613f0ab03975513e3520e635513d35112734f12634d12534b12435713c20713b2050039320624d70204b400b49b00a3590e52090070af0017f00009db1230009870620082030162010151ff0141fb0111fd03b5ea00e0b00020ab02a76113a2050030ad06334d1259320622070e474c0e34c000c4ad00f49b00a2090070af0017f00009db1230009873511270082030162010151ff0141fb0111fd03b5ea00e0b00020ab02a7611392050030ad02934d1259320622070e27440e14c000c4a501049b00a2090070af0017f00009db12300098734f1260082030162010151ff0141fd03a1fb0115ea00e0b00020ab0397551382050030ad0e09320622070df73e0de4b400b49f02449b00a2090070af0017f00009db12300098734d1250020ab0380b100e5f00375eb0111fa0082031372011361ff1351fd1347401332050030ad0639320622070dd74c0dc4ad00f4a101a49b00a2090070af0017f00009db12300098734b1241327ed1317ef1303f212f44612e00612d05a12c7f100a49a12b93206298612a0ae1297f31287eb1277e91267e71257e51247e31230009db123,
0x10422a507c15509e2a906c2a706b2ad00915d0066ac04155c09d6b806a00093241940d15a15815600800308717d40617c5ff17b2040082070320b100e5eb0653000232fd10a72309c05601c05904420307a4830262010791ff0781fb0371fd0772ff1092fb1082f71072f906f5d206e60b0307770455fb0405f302f5f105a5ef02e3560dd30302205b01b9870624d70204bb02c4af17a4ab03f4a302b4a101a49f02449b00a2090077f00009db1230006fb1a90ad05c06501c05708005904345901f45101974d0637450290ac0020ab0860b100e5a80365a002d6f807f3560dd05b01b9870624ad00f4a501049b00a0af0017f00009db1230005ea3002fd1a705c08600d2ab0422a507c2a906c2a706b6ac0416b806a0020040050c42a303e55407b00904915201758008e15709915b0971550981590962ad00915d00600700540c0184050274180284300569330032040081fb07e5fd04674c01f45805c05801c0570ca20703246c03420104f1ff04e20304d1fd04c0b100e1b107570d0c95a803662805776002a61001e60401d3560dd05b01b9870624d80214c000c4b400b4ad00f49b00a2090077f00009db1230005ea3002fd1a70ab05c0861791aa0131a91781a71771b107505d0661b30129870620002f71ae1ac0850853000232f70862f908a2fb0892fd0882ff0873030229870620001b105c07517600800400305900506d4310e24840c87780c70aa0020ad0906d012658008e2ad00915d00600700593309b3000232f70862f908a2fb0892fd0882ff0871b00131af0e81ab0e71a90c01a70750b100e5eb0663560dd3030221b30129870624d802149b00a0af0017f00009db1230001ac05d0661023fd0485a005820400820703220307a2010794510191ff0781fb0371fd0770b100e60b0305fb0407450295f50955f302f5f105a5ef02e3560dd4bb02c4ab03f4a50104a302b4a101a49f02449b00a2090077f00009db1230005ea1b10ad05d0900c115a01715909215709115509015308e00058015c08e1752ff07d7000c640c0182040081fb09a20104f1ff04e20304d1fd04c5f504761001e60401d0aa0020ad0297440194500585a10fc20703230003d2fb0c52f91063560dd9870624c000c4b400b4a50102090070af0017f00009db1230001af0b005d0e810445901f74d0630ac0020ab0397550254610c25b00e85a91053560dd4b400b4ad00f0af0017f00009db1230001ab0b005d0e70c046c03476002a0aa0020ad06374c01f4581045bc0ba5a91033560dd4c000c4ad00f0af0017f00009db1230001a90b005d0c000d2ab0422a507c2a906c2a706b6ac0416b806a0020042a303e0050c400904b55407b54306415201715709915509815b09715909630108d6f80c32f617440c0186040697550254610c25b00e71b11022ad00915d0060070053fd0484050274180283f304a93300320400820307a2010791ff0781fb0371fd07761010160b0305fd05b5fb0405f50955f302f5f105a5ef02e0ac0020ab02a7610345eb06646d0c01ad0942070325bc1005a002d3560dd4c000c4bb02c4b400b4ad00f4ab03f4a50104a302b4a101a49f0242090070af0017f00009db1230001a70b005d07501715b0c115909215709115509015308e5810590020040050ff4310686d01260090336290672ad00915d0060070050b00359330032040082070df35403c2030162010151ff0141fd03a1fb0114d80212090077f00009db1230005eb1ac05d06601715b0c115909215709115509015308e5810590020040050ff6d01262ad00915d0060070054310680090339330032040082070df2030162010151ff0141fb0111fd03b6290675ea00e0b00020ab02a0ad02934d0fe76103474401946d0c045005805c0fd2fe0232fd1732f71725bc0bb5a10fc3560dd3030229870624d80214c000c4a501049b00a2090070af0017f00009db1230003002fa2f81af03d0930080fb55c0fa15801715703c15512b1531296931712a800d2a712c2a512a2a312815b1274101702ab07560816f3f206641802840c01861001e60401d0aa0020b116e2ad00915d0060070059330032040080ad0652070df2030162010151ff0141fd03a1fb0114c000c4b80764b400b49b00a2090070af,
0x12a505369d0836990813fd0483f905560d08c5f50475f103875c0aa74401974005046811645004344c0705b80d55a002d59c0821a60131af1941a91035a80681ab1935bc0674580bc2a90312a30521b10756a505105d0662ad0095eb03c46c0344050271ad0599330033550350b103376002a5fd0463560dd1b30129870624c000c4bd08b4ad00f4a50104a101a7f00009db12300074d2050ab0590050671156fb0652fc0231a80132f70851af03d30108d2ff0d32fb1922f91916f81141b107505d0661a70363030221b30129870620005ea5a84594041ac1aa0590680c92fc02330108d2ff0d36f81145a910570c1902fb0d42f91131aa0132f70851af0bb1a90ba1a71001b107505d0663030221b30129870620005bc46d4594041ac05906700d2ab0732a70a02a50a92a90312a30526cf0726a505142f05d4050276270715fd04677602674c01f48204445805c05801c05706305d0c25b00b94600252ad0097540399330035d20a65a80d13560dd05b01b9870624d70204b400b4ad00f7f00009db1230002051ad0ab00505905900200400506d4310686d012600903362906758008e2ad00915d0060070059330034d80217f00009db1230002050b103300400305900506d4310680090332040082070df2030162010151ff0141fb0111fd03b6290675ea00e0b00020ad06334d18f6d012658008e2ad00915d00600700593309b3000232ff0d36f80ea0ab02a76103446d0d074c01f4580882fb10d5bd0cf2fd10e2f90a72f70d23560dd3030229870624d80214c000c4ad00f49b00a2090070af0017f00009db1230001ad05c05706303e2a200d1520171591121571112a906c2a706b2ab0422a507c15b11015509e56810f6b806a6ac04155c09d00200400909140c07470005446008a4180286101010050903fb0603f705f41305e20400820307a2010791ff0781fb0371fd07760b0305fb0405f302f5f105a5ef02e0ac0022070320b108934f0e12ad00915d0060070054050a893309b3000232ff0887450eb35318e34d10c3510e334b0dc45118d0ab02a76103446d0d06f90802fd10e2fb10d2f90a72f70d25bd0cf5b00b95a80d15a109474d0bc3560dd3030229870624c000c4bb02c4ab03f4a302b4a101a49f0242090070af0017f00009db1230004581ad05c0570880ee15a01715518c1590fa1570f91530f55690ef55d09300041940d15c00909101715b0be1570bf2a600d2ab18b2a518a1551891591886b31872ad00993318669718554718415307b5550c400904943006d2a90312a305258008e6a50510004124043fa3f615c0050901837000c640c0186040697550253560dd4b400b7f00009db1230005b14603012050ad05708a00400305900506d6d012658008e2ad00915d0060070054310680090339330032040082070df2030162010151ff0141fb0111fd03b6290675ea00e4d802149b00a2090077f00009db12300040435235034e34c34a0b108900400305900506d6d012658008e2ad00915d0060070054310680090339330032040082070df2030162010151ff0141fb0111fd03b6290675ea00e0b00020ad04534d10c0ab03977602676103475502548209c46d0d04610545d20a65bd0cf7220a570107d3560dd4d80214d70204b400b49b00a2090070af0017f00009db1230003502ff1ad05c0570881822f80232fb10b7181812f70851af0a42ff07d5b40a37000544780ce4640a246002576c0cd7580a17540393560dd3030229870624cc0cc4b80764b400b7f00009db1230003002fc1ac0ab05708700d2ab0732a70a02a50532a90312a30526cf0726990816a505100400400308715718015b17f15917e00904958008e2ad00915d00600700542f05d43005641802840c0184050273f90559330032040081fb07e5f10385fd04662707174005074c01f77602644c07045809f48204405801c0570ca46c03420104f1ff04e20304d1fd04c62805776002a61001e60401d0aa0020ad06570d0c96f807f2fc0232ff1092fb1082f71072070320b100e1b10752f906f5d206e59c0cb3560dd30302205b01b9870624d80214d70204c000c4b400b4ad00f4a101a49b00a2090070af0017f00009db1230006fb5ea3001a905c06503e2a200d1520172ab,
0x11a90b41ab0b31af0a440c0741fa0085d00b25cc0b15b40a37000544840c84800b047c0af20104f1ff04e4640a246002520304d1fd04c05601c1b10757780c77740ae7700ad61001e7580a175403960401d05d0660aa00e1ad01420700a3560dd1b301205b01b9870624d80214d40ac4d00ab4c000c4bd08b4b80764b400b4ad00f4a50104a101a2090077f00009db12300030120405801606c2a800d2a706b2a303e1520171591121571112a507c15b1106b806a56810f0090912ab04215509e2ad00915d0066ac04155c09d00093241940d00301506305601c05d0584510197450475f409a1fa00820104f1ff04e20304d1fd04c61001e60401d0aa00e5a109420700a3560dd05b01b9870624c000c4b400b4a50102090077f00009db1230002041ad0580140805a803645901f1a601374d0461a90b41ab0b35fc07e1af0a45d00b25cc0b11fa0085b40a36f807f4800b047c0af20104f1ff04e4640a220304d1fd04c2fc0877740ae7700ad61001e7580a160401d05601c1b10750aa00e05d06620700a3560dd1b301205b01b9870624d40ac4d00ab4c000c4b80764b400b4ad00f2090077f00009db1230003002041ac05801103b0b00020ad02e5ee07734d0de1fc0081ff0142010151fb01173f03a20301620700a49f0242090070af0017f00009db1230002040aa00e00e0b00325eb0df3560dd49b00a7f00009db12300020700a07a60b0300ac0020b100e5eb0164bb02c49b00a0af0017f00009db1230002030aa0160795fb0400ac0020b100e5eb0154ab03f49b00a0af0017f00009db1230002010aa0150785f302f0ac0020b100e5eb0144a302b49b00a0af0017f00009db1230001ff0aa0140115ea00e0b00020ad05a5f00374a101a49b00a0af0017f00009db1230001fb0aa01103a1fc0082070df2030162010151ff0141fb0115ea00e0b00020ad0e049f02449b00a2090070af0017f00009db12300073f2040aa03a0082070df2030162010151ff0141fb0111fd03b5ea00e0b00020ab08534d0fe44a19c0ad02974401974005045004344c0705a002d59c0821a60881a906f05d0661ad0a72050236ea19b3560dd9870624a501049b00a2090070af0017f00009db1230003002f905902300e0b00325eb0df2060081fb03720104f1ff04e20304d1fd04c5f103861001e60401d3560dd4c000c4b400b4a101a49b00a2090077f00009db12300074144b2040ab08500d2a50532a906c2a706b6990da6b806a0020043f90554180280050675f103861001e2a303e0aa00200904b0ad0292ab1185480d954306474c01f74401974005015201745805c45004344c07015709915509815909615b0975a80365a002d59c0821a60881a906f1b10753f304a05d0662ad00915d0060070055eb03c1ad0a79330033550350b10333560dd9870624c000c4a50104a101a0af0017f00009db1230003002f92050590230d21ac0852f60231af03d3030229870620003002fe2fc2fa2f802219a2a200d2a706169d0833fd0485f50477440194500435a00841aa0131a906d3010c62ab0732a91172a50a96cf07242f05d6270717760264821991af0fd70107d2fd07f2f70c31a70361b10756f909f5a905c05d0662ad00945901f4780ce46002540c0181ad05993300374d06776c0cd75403960401d7220a53560dd1b30129870624d70204cc0cc4b400b4a50107f00009db1230002ff2050ab05900507d0131ab0d41b107505d0661af0c51b30129870620002fb1ac1a81a60891061ae0131ab1131b107505d0661b30129870620002f91ac1a81a608810b7181982fa0232ff07d7001975c91965b11952f906f3030229870620004794613002fc2f61a905c05906d0a02a600d2ab0732a50536cf07269908142f05d3f90556270715f103877602674005048204444c0705d206e59c0cb1a80131af0681a70361b10755a905c05d0662ad00945901f2a90312a30521ad05993300374d0676a50513560dd1b30129870624d70204a101a7f00009db1230004042051aa0ab05900506800d2ab0732a70a02a50a96cf07242f05d6270717760262ad0094820449330032a90312a30525d20d83560dd4d70207f00009db1230006a42051af0ab0590050680e94140d76b40d62aa00d2a7061,
0x174112473d12505601c05d0661ad0591b10e20040040090910030154840c84300564800b047c0af4180284640a27780c76280577740ae7700ad61001e7580a140c01860401d05900a3000082ad00915d0060070059330032040073560dd1b301205b01b9870624d80214d40ac4d00ab4c000c4b80764b400b7f00009db1230000ab00c00e00400400909100301541802840c01861001e60401d0aa0020ad00a15d0060070059330030b10332040074c000c4b400b0af0017f00009db12300005900a09f6f80a840400e45901f74d0673000082040073560dd0000ab05900500e0732aa00d2a50a96cf07242f05d6270717760262a706169d0833fd0485f50474820447440194500435d211f5a00842a30521aa0682a90316a50512ad0099330032040073560dd4d70204a50107f00009db1230004040ab05900500e0751b00131af0d81ad0a61a906e05d0585d30444830267770451ab0841a702d5a10434510197450293560dd1b30129870624d70204a50107f00009db1230000ad05900a0131af0d81a906e1ab0841a702d5d30445a10434830264510197770457450290ac0020ab00a1b107505d0661ad00e0580080b10332040073560dd1b30129870624d70204a50100af0017f00009db1230003000080c51ae0131ab0d41a906d2fa0224780ce2fd07f2f70c31a70365a905c2f90232ff00a76c0cd4600257540396f909f45901f74d0670040041b107500909100301505d06641802840c0181ad00e05800861001e60401d15d0060070059330032040073560dd1b30129870624cc0cc4c000c4b400b7f00009db1230003000ab00a00400909100301541802840c01800505961001e60401d0aa0020ad0457760264820440580085d20a615d0060070059330030b10332040073560dd4d70204c000c4b400b0af0017f00009db1230003001ad00e07d00400400909100301541802840c01861001e60401d15d0060070059330032040074c000c4b400b7f00009db1230002ff0ab05900a00400909100301541802840c01800505961001e60401d0aa0020ad02974401945005805c00a5a10941ac00815d0060070059330030b10332040073560dd4c000c4b400b4a50100af0017f00009db12300030005800806305601c05b01b9870620001ad05c05800a1a32fe0222f91182fb1a22aa00d2a50532a70612a90316990da69d1226a51210020040050906f10db41305e4050274510193fd0483fb0603f90553f705f60b0305fd05b7450295f50955f302f5f105a5ef02e0ac0020ab0872a303e00904b55407b54c1205480d954306415201715509815709915909615b0972fd0865a002d1a60081a900a05601c1b107505d0663f304a2ad00915d0060070055eb03c9330033550350b10332040073560dd05b01b9870624bb02c4ad00f4a50104a302b4a101a49f0240af0017f00009db1230003001ac0580080a52fe0222fb1a12fd11572309c6fb0652f906f4830267770450ac0020ab0ae7750b04810b205d0665d206e5d10b45eb03c3550350b10332040073560dd9870624d70204d40ac0af0017f00009db1230003001ac1a905700a10a2fc0222ff0a572309c4830267770450ac0020ab0ad7710af47d0b15d211f5cd0b31aa0131af03d2fb0892f90881b107505d0660b10332040073560dd1b30129870624d70204d00ab0af0017f00009db1230003001ac1a81a60570080070580080002040070141ac0113010160002040580081a01ae0131a90cb5b91161ad0d159d0704690aa75d08c5a905c45901f74d04644d05074103860c1195fc07e1b107505d0581ab0841a702d5a10434510197450475f409a5f00371fa00820104f1ff04e20304d1fd04c61001e60401d0aa00e20700a3560dd1b30129870624c000c4bd08b4b400b4ad00f4a50104a101a2090077f00009db12300020405900700d2ab0d62a90312a30522a50532a70616b50d76a505169908169d08300400400301541819f00904970c0ca43019e46c03458008e72419d76002a2ad00915d00600700593309b4050a83fd11e41511d3f911c6f90806f10db70911b6ed11a4690aa45901f45101944d0505b80d55a80365a002d59c08275d08c74d0467450477410381a601360c1195fc07e5f409a5f0037,
0x10b81ac06605c01c05705446002575406960501870107440d0032fd0b76f70b64030b55fb0400ac0020ab00c05900a3000080b10332040073560dd05b01b9870624b400b4ab03f0af0017f00009db1230000000422aa00d6ac0412a90fb00200400904b2a70f82a50f62a30f35430ec15801715501015b01215701115300e00509041305e4050273fb0603f705f60b0305fd05b5f302f5ef02e0ac0020ab00c3f304a2ad00915d0060070055eb03c9330033550350b10332040074bb02c4ad00f4a302b49f0240af0017f00009db12300040d0030b81ac06605c01c05705446002575406960501870107440d0416ad0422aa00d2a90f22a70be2a50f12a30f000200400904b5430ed2fd0b76f70b600509041305e4050274030b53fb0603f705f60b0305fd05b5fb0405f302f5ef02e0ac0020ab00c05900a3000083f304a2ad00915d0060070055eb03c9330033550350b10332040073560dd05b01b9870624bb02c4b400b4ad00f4ab03f4a302b49f0240af0017f00009db12300015b0120b81ac06605c01c05705446002575406960501870107440d0416ad0422aa00d2a91176cf1ac2a70bf2a50f72a30f457e1ab00200400904b5430bd2fd0b76f70b600509041305e42f05d4050274030b53fb0603f705f60b0306271aa5fd05b5fb0405f302f5ef02e0ac0020ab00c05900a3000083f304a2ad00915d0060070055eb03c9330033550350b10332040073560dd05b01b9870624d70204bb02c4b400b4ad00f4ab03f4a302b49f0240af0017f00009db12300015701109d55d09e00200400904b54308f00509041305e4050273fb0603f705f60b0305fd05b5f302f5ef02e0ac0020ab00c3f304a15d0060070055eb03c9330033550350b10332040074bb02c4ad00f4a302b49f0240af0017f00009db12300040d1550100b81ac06605c01c05705446002575406960501870107440d0416ad0422aa00d2a90312a70612a50536a512169d1226990da2a303e55407b54c1205480d900200400904b5430642fd0b76f70b600509041305e4050274030b53fd0483fb0603f90553f705f60b0305fd05b5fb0405f50955f302f5f105a5ef02e0ac0020ab00c05900a3000083f304a2ad00915d0060070055eb03c9330033550350b10332040073560dd05b01b9870624bb02c4b400b4ad00f4ab03f4a50104a302b4a101a49f0240af0017f00009db12300015300e0d62aa00d2a31a96b50d72a90316a50512a706169d0832a50536990816951a841511d4050a83fd11e3f911c3f51a770911b6f90806f10db6ed11a6e91a65b80d55a80365a002d59c0825981a51a60131af0a41ab0b31a90b44690aa45901f45101944d0504491a45b40a35cc0b15d00b275d0e474d0e57450e6]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_2861080576 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_2861080576) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_2861080576 12 c_Sw_m5s3_2861080576 (by decide +kernel)

theorem lb_m5s3_2861080576 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_2861080576 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_2861080576 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_2861080576

def f_m5s4_4274843648 (x : Fin 5 → Bool) : Bool := (4274843648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4274843648 : List ℕ := [0x100000000000000000000664001a400000000000000103000610bb6f0a40081e06002050000095b8700119002680000000000000005791f003a30000000000000000010800000ec4000020400000000000015f0000000000000000000000000000c40000000000e3c000000000000000a2001610836c09c00000000000000000000730007a0000000000000000000000346003a20000000000000000000000000001970000000000000000000030c85ca989000009a400000000000000000000000000000000000000000000052000b400000000000000000000000000019600000000000000000000308d6c980000000002670000000000003470014a00000000000000000000304a80021f00000000009980000000301450000000000000000026500000318a4098417142509023088210020000155cdd6a84a115a5090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003703cc00001c660c0000000ee8860004e0f4000000000000000000000000000000000000000000000000000000000000000021e000880014b0035400000000000018b00000000000000000000828000000000000000000026d3a31d0c06b0009c0000000231969dc00000001cc0000000000002c50000000000000000031f0000000000000000000000000d040000000c64000000000000000000000000317000000015a51842c731b1e062002e5002ad0000061c005353f0000000000000006e00000000000000000000000df0000000000000002d49500034000000000000000000000000000000000001fd00000000000009448800000000000000000000000000000000000007b0000000000000000000000000000000000039b00000001fc6a0000000000000000000000094c000000000000002746753b2852d4b12b4a8b8001f900137389367e16d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a485c9a16a1600000000f035614b32cb0000000000000000000000000000000000000000000000022cb354c001d800000d6aae003a40000000000000008ee27003a90038d0018c2c45b2286800000d640000000002330000000368000000000000000003b0000000000000000000000000000000000000000000000000000000000066ea3a71406e000000000077800641c9000000000000000a20000000000000000000000000000a975fd9800a780000000000000000000000000000038ae2d9b254000000000000000000000000000000000036400000000000000000000d13830000000294a4e92a0e91000000000000000002ab00000610541184b14c45000009825f97a5d00000000000000000000000000000000000000000000000000000000028000392a0400e4400003ab00148506d300000dc400000000000000000000000000000000000000000000000eb62f00000002bc000000000000000d3b82001b65a0a54311700257e0780eb2b50000000000000000000000000ed1f200000000003200000000cc66accb23003166616f244dd002d559400001f4003b6af800de7af000000000000221ccec054f36cd6bf0000000000000000026b000e1485b00000000000002b4000000031200000003b500000e72b30017f5f9c02dd72000000000000310d2b496a5324013191c2d0681e07018018090540c01408,
0x1000000000000000002fa0004f000000000000000bfc000000000000000000000000000000000000000110000000000000000002fd000000000000000000000000000000000000032700000000000000000000000000028d0000000000000000000000000001be5e1ba00000a6698a5e9653a95000000000000000000000000000000000514d672d5f55a811444d12331110035d4bc00000dc6adaa6b10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007200050800002a60000000071001d3000cf00000d5800000000000000000000000000000000000000000000000000000022d001d5000f80000000000002aa0023c0000000000000000000000000ba0000000000000000e41ec00758002a8a75ac55001cb0022600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c1640088cb09c67083750000f1002e2000007800083ae60017600377000000000000000000000037b000000000000000000de003780000034deb000000000000000000000000000000000e6a1800000000019f00000000000000000000000000000000328000000000000000000000034800000000000000000000002304f8006ed54000000000000000000000000000000000000013ccf33fd84003f8004b8fd003300032fcbb2dcb32b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046000000d43bc00001d70006f2bc00000000000000000000000000000000000000000000000002350039f0039e000000000000000000000000000000e240000000000000036e634003d8b300000003840000000000000000000000000000000000000000ecc0000000000000000000000000000000000000000000000000000000005248300000644000022b000000000000000002e000000000000000000000000000000000000001db00000000000000000000000000000000000002dd0000000000000000000000000000000000000000000000000000000003b8000000000000000002da6f290a3e8e00000000000000000000000000010e35ed9b63a5b5c00001e4c3b0dc330b00000000000000000000000000000000000000000000000000000000000000000000000000000000001b500000001475980000000000000000000000000000000000000001ae001f300000003750000000000000000000000000000004298500000001d200000000000025b000000031500000c9322c8400000000000000000000000000000000000b9001ee9dc0000000000000000000000000000000000000aec0000000003147bc000000000000000000000000000003730000000000002ba00000000000000000000cd000000007d800001ed0000097000000000000000000001563f0db545a400102000355d400d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00000000000000000000000000009f40000000000000000000000170000a8000000082000000000003e00033000000000000000000000000000000000000000000000000000000000000000000000000000000000009d00081000000000000000000000036a0021a00000,
0x1000000000000000002e782c009cc003d1b17c000158310000000000e162251000960000000000000b24000000000000000000031e00000000000000000000c68000034000000000000031800000000006c800a7e6f3fc000f03400000000002589b8400000000000000021d001b700000000000000000000df800003630000000167000977aa51000000000000000000000000000000000b21d343000000000000000000000000000000000000032900000001e900000000000039a000000000000000d3570dae857a1a700000000000000000000941b41b000d4ea980f4279c5f46800000001fc9e9d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8c000007000000002a22b40085400000672b98f00000000000000000000000000000000000000000000000000002ca000008d0b50000000000d700000000ac00000000e98000038800000000007861b000003dc0021f6d638720035b00000e1a3200000000000000000000da4000000000000003b20000000000000000000000000000000000000000000000000000000001ddd80001f0000000084c3a0000000000b1084f00000000000000002e1a240000000000000000000000000000000060400001dad9c00000000000000000000000000000000b3800002de18c000000000000000000000000000000000000000000d9400000000000000000ee68a000000000000000d3edba100080b4c0000000000002ac0000000000112f62250d000000004d000001a8004c0005800000000000000000000000000000000000000000000000000000000000000000000000009f8000000000000000000027f00000000000000000000b4800002d100000002762ac0000000001330037200000000000000000000000000000000000000000000000000003ae0000058e2e00000000000000000000dff7600000a6c000000000000000000010b9b3c676400000005b899966c100000b5800ae4000000000000003a10000000000984000000000262c8000000c900000000000000000000e4000000000000000000001395640073800000007e8920026400000001640000000000b7c0000000af4000000000000000000037aae0000024f75000002d0b3c00000000000000000000000000000000b7000000004977400000000000000000000adc000031100000000000000000000003b7000000039dad800000fa4ea09e8000ac80000000c3c0000000000000000000000065a112400000001f4eb000000e000e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800a8400000000000000000000650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0000000000000000000000000002a8000000000000000000000000000000a7000eec00000000000000000001f710c006cc0000000c02fe00000001ca0000000000000000000000000001e6000000000000306000000000000000000000000000000000000000000000d140000000d2c0000000000000000000000000000000000000000000016c0d8006b4000030500000bf2fb000a90000000000000000000000000000e700000000000000000000000000037d00000,
0x100000000000000000225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf4000000000000000000000000000000000000000000000000000000000000000000000000cf80000000000000000000000000000000000000000000000000000000000000000000001710000000000000000000000000000000000000000000000000000000000000000000000ac400000000000000000000000000000000000000000000000000000000000000000002e8c755dc7561790000023505000000000000000000936e5747fd3d5cc0000000000000000000000955a669529c1dc138c00000000000000000000002330ac2708916439063ee64cad8a4490a408f7980000000000000000000000000000000000000000000000000000000000000000000000920d868d4f49cd9540a046d1c475823aac8b1ec67120c0011670ce9e5dc2d4a0fd44000000000000000000017a6f57d5f17b7eeaf741cf4833a61a20b928200000ce4cbce33b00000000000000056e4e9364c92cc53ecda4a13454a4a6be4998f01c0b0303f0405832001240a1df202ef4980d9181b05000002f00b01702c00002f10400200c00002f203804029629b8470040007c0000000000000000000000000000000000000000000000000000000009e40000000000009e00000000000000003b00000000000002fbdc00000000000000000000000000000000000000000015c00000000000000188000000000000000600000000000000000130000000000000001d4000000000000120000000000000240000000000000404000000000000000a30000000000002ee0440000000bb4000004c0000000000000003940000000000003e40000000000000740000000bb0000000000000000001740000000000006480000000000001000000000bad0f00000000000002b00000002ea1280000000ba407002f8bcef91d8000035e000000003f8040000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e8000000000000000000027b00000000ac000000039633400002f40007934a2a000000000000000000000000000000000000000000000000000000000000500d18a0000000000000002a786395000000000000394000000029db0c7e00000260000000027ca6002520000086506b08000000057000001a247b930000041c000000000000000006fd5d000000000000000a1c002fc00000000000000000e3877000001b4000000022d380000000000454ed8a4000000000000001430028b0000000000000008fd9500000000002f8000005e23df500000000000000000000000000000000000001e348d770000000000000000019400000000002f400000003832500000000000000000193a3000000002f000001e223a9a00000000bb00000000df000000000004800000ce181fe000000e40000000795f1c4dcd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d100000000ee3c800b8ef5000f50dc580000000000000000000000000000000000000000000000000000000000002d864670000000000000000000018a00000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1f0bc3f13c500000000000000000000ef000003bdef800efc00000000000000000000000000000000000000000000000002248ea388e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d99e8dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000006819a000000000000000000000000000000ea80000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4274843648 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4274843648

def c_Sw_m5s4_4274843648 : List ℕ := [0x126924740d1ab4130db4111aa40f1a940b10325f25426525795324026325626125525d2515d515e5dd1025f71015d10a15d30c35d815d5c80c25c00c15bc0c05ba0bf7d915c7e107d7fb0757d50767d70be7dc15b7cc0bd7c40bc7c00bb7be0ba1bb0030070098a61e30b50b910a08b46e23d26b0160b300ac7112564c01e63201262f04762a1006280a262601061f01c61703f61302a611049a26000cc72e8000bc45b93672c11a431c78b1ef0b000b0af05e76712c0b300ac711250005dc5b92650b425731b77f0fe0b000b0af05e76712b0b300ac711250005d05b92630b425631a77f0fe0b000b0af05e76712a0b300ac711250005d05b92610b42553197823180b000b0af05e7671290b300ac711250005d45b925f0b42543177803160b000b0af05e7670b70b300ac711250005d25b925d0b425124741602c4150d741902bc7112500041241040e40c40a2690b42470081b30ff1b51311b71a81b11306ba0481b915a0040070091a400307c1bb00300700986915550c0a0000bc47673672c126724525952f2587882576dc2560ae00b0b10fe77e1595241586d33155da2551b80081b72541b31a41b112835f3147de2513651ee8793131b51a55d10a13631ed36125b7d507688825a8810b886d1ec10a08b0b515746e23d0b300ac71125631074626010a26000cc72e80003672c12671ba0091a425952f2587882576dc2565da2551b80082c001b1b72541b51a51b31a41b11282bd15600800700307c86915536601d3652e936324636124535f2442bf03400512f5a012e8a624241602c36900d1bb00300700954b15451c2535141eb50c0a050e2525101a741509fbc50272660172692407a53122bb0242b90232b70222b50212b302040f1ea41315340d12d4110fd40b0fc26512c26312b26112a25f12925d0b77fb0757de2517bc0117762509241e976e1e89181e79141e676605e76824f76a1a610a0141071a10ae00b10503e98a1e50b11e49a903746e23d41902b26b0160b300ac7112564c01e63107462f04760f0062c301a109013a26000cc72e80009535f65d95c95c15bd5bb5b90b42400081b71521b11286cb24e1b31a41b51a500800700307c1bb0030070091b924d8690fb000bc451d50d36536236035e0042e93116c33101b40081b11281b31a400800700307c1bb0030070091b70fa1b924c8690da000bc451550d36336035e0042460081b30b61b11286bf0f900800700307c1bb0030070091b51511b924b1b70d9869150000bc451150d36135e00424530f6bd30e0080071b000800307c1bb0030070091b924a1b71271b52491b32488691a3000bc450f50d35f00424430d36401d36330c36130b35f30a3671e30008a636824202c41724740b14f40d0d840f12641114e4131a24150d741902bc711250009152690b424024646324046123d46724446524246d30946b3084693072c0306c71125471245cc72e800046e23d01b2bb0242b90232b70222b50212b30207bc01110a0141071a198a30510508a98330446824646b30346d3022bd0152bf00ebc400cc1a1252c130146f3004612e94632ea4652eb4672ec62f04762601060f0064712452c301a109013a26000cc72e8000c7112501b2bb0242b90232b70222b50212b30207bc01110a01410509e98f2ff10705d97a2fe2bd015bc400cc1a1252c12442bf24363201261f01c60f0062c301a109013a26000cc72e8000c714672ec01b2bb0242b90232b70222b50212b30207bc01110a01410509e98f2fd1071e29762fc2bd015bc400cc1a1252c12422bf24163201261b05c60f0062c301a109013a26000cc72e8000c714652eb01b2bb0242b90232b70222b50212b30207bc01110a01410508a9832fb2bd015bc400c1071e1c1a1252c12402bf23f96e14d62601061302a60f0062c301a109013a26000cc72e8000c714632ea01b2bb0242b90232b70222b50212b30207bc01110a01410508a9832fa10723e97c2f92bd015bc400cc1a1252c123d2bf23c6260106210f860f0062c301a109013a26000cc72e8000c714612e92f8a232f7a252f65622f55e82f4a2702e63e2f3a212f205c2f10b22f01082ef50c1a0006046bc400cc1a125c702eea292eda1f2eca1d2eba1b2eaa192e9a172e8000cc72e8,
0x140d1ab4111aa40f1a96d424f1b51a54130db40b10325f25426525726125526325625d2519532405d71075d515e5dd1025f71015d10a15d30c35d815d5c80c25c00c15bc0c05ba0bf5b80c57db1067d915c7e107d7fb0757d50767d70be7dc15b0b50b97cc0bd7c40bc7c00bb7be0ba7bc01110a08b46e23d26b0160b300ac7112564c01e63201262f04762c08f62a1006280a262601061f01c61703f61302a61104960f006a26000cc72e80002c10091a51eb51524676e1e80050488690da3621a50ae00b0b11ef35f24436115178a26cbc502726601726924740d1ab4130db4111aa40f1a940b10325f25426525726125526325625d2519532405d515e5dd1025f71015d10a15d30c35d815d5c80c25c00c15bc0c05ba0bf5b80c57d915c7e107d7fb0757d50767d70be7dc15b0b50b97cc0bd7c40bc7c00bb7be0ba7bc01150c01853026b1b926a1b11af10a08b6bb1316df0a46c60e046e23d26b0160b300ac7112564c01e63201262f04762a1006280a262601061f01c61703f61302a61104960f006a26000cc72e80002c11b50091a500b0b10fe0af1a677e15976b1a75241585110f96d30906be0b61b20081b73301b11281b924a3671a41bb003bc502726601726924740d1ab4130db4111aa40f1a940b10325f25426525726125526325625d2519532405d71075d515e5dd1025f71015d10a15d30c35d815d5c80c25c00c15bc0c05ba0bf5b80c57db1067d915c7e107d7fb0757d50767d70be7dc15b0b50b97cc0bd7c40bc7c00bb7be0ba7bc01110a08b1b526946e23d26b0160b300ac7112564c01e63201262f04762c08f62a1006280a262601061f01c61703f61302a61104960f006a26000cc72e80006d42c100924f01b2b92682bb2672b72662b52652b32642bf0a32bd0407cd08e7df1057c50df7c108d7bf0de7bd05f63107461f01c61703f61302a61104960f0062c301aa26000cc72e800056350d2c010724d32f3be0193bd32e3bb32d3b932c3b732b3b532a0008fc54b3c024c3295730dd9251665c904e97b1f446e23d61f01ca26000cc72e80007cd4172bf1050b11e332891c3275c132656a32597332446e23d61703fa26000cc72e80007c54172bf1050b115f15f00200700512f6f825f8a61e30090186bb1a81b60081bb0031b325836624b1b52420071a0000bc454a50c3641b81b012f0081b12451b32581b52421b924a1b72591bb003bc504600706900054a50c36624b0081b51511b31ae36001d35f2441b924a3651650092631b71641b11f33671ad3631f21bb0038991326d1163893162bc516100053c5365223680052491ac46c08c57b1602be01b2bb0242b90232b70222b50212b30207d50762bd1047bc01162601060f0062c301aa26000cc72e800098346a4684664644624602c010b2482491b40081b32481bb0031b7127000bc435f1b81b024400700504800307c50c0a076605e0ae00b0b12448863238690fb36401d36324c36124b35f2620091286d432236900d0070096d81f16bb1300b300ac71125000bc45d65d25d05c95c15bd5bb5b93662671b10b412824600504850c0a05141eb76605e76e1e80ae00b0b12448863210070098690da0b300ac71125000bc46d96d56ba5d65d25c15b936336035e2670b400824c00700504800307c50c0a076605e0ae00b0b12448863200070098691500b300ac71125000bc46d96d56ba5d65d25bd5b936135e2670b400824b31f00200700526152b31e78531d0008876d96d55d65d22670b100800624425276824f50f24435e1280ae00b0b10fe00526177e15952b26052415850c0186d81f16d30dc6bb130bc50270b300ac711250005d05bb2671b10b400912824b36001d36324c36524d35f24a36900d000bc43661b924a0c436401d36900d00901835f1273610d93630fa6bb1a8000bc450c3661b725900700315f00512f8a62426f825e00901836900d6bb131007069000bc454a50c1b524225d6f915f00200700512f8a624200901836900d0070696bb0ff000bc454a50c1b325825c6f915f00200700512f8a624200901836900d0070696bb130000bc454a50c1b12450081b725f1b525e1b325d1b125c6f915f00200700512f54b1547a51f00b000b0af05e7672451b915a0091a4266017,
0x12797e00a510401410705f1bb00310b1567bc040bc501564427864227763201262601060f006109013a26000cc72e800052850d2bd0090bb2620090186bb1301b0244000bc450c35f1b80ba2441b924a35e01d3651091b10dc3670b83612763631b4bc516188c16d6d20918801f989a27500053f5315253680030b90052111f820f13620d0e120b1352091f720716c74f27405800405b07e8fc24c54a33626601726302f26106a26927378a2727671b35dd1f65b813498f1b296a2713c100f21300105d00226504125f07725d0615870605a103405f0c656202546c08cc1b00e77e1b12be01b5d116b2bb0242b90232b70222b50212b30202bd1049832487e107d7fb0757bc01110a01410503e9a90375f70382c107c46e23d26b016c7112564c01e63201260f0062c301a109013a26000cc72e80007a579846a4684664644624601060b50a13351b40081b33340006cb1ba1b81b61b008b0081b30ff1b51316ba04800400700307c8690fb36401d35f2441b112850c24b1b924a3671a436900d1bb00300700954b154bc502726601726924740b10341127040f26f26516925f16825d1087a51f04130db9531e426125526325692d26e5d71075d30c35c80c25c00c15bc0c05ba0bf40d16a9391b05dd1025f71015d10a15b80c57db1067d70be0b000b0b50b97cc0bd7c40bc7c00bb7be0ba7e107d7fb0757d50767bc01110a08b0091a51b71a936115b36315c0af15d46e23d26b0160b300ac7112564c01e63201262c08f6280a262601061f01c61703f61302a61104960f006a26000cc72e80002c107c0081b30ff1b51316ba04800400700307c8690fb36401d35f2441b11281b924a3671a436900d1bb00300700950c0a0bc502726601726924740f1ea40d12d4110fd40b0fc9141e64131539181e79241e926512c25f12925d0b726125526325676605e5d71075d10a15d30c35c80c25c00c15bc0c05ba0bf5b80c57db1067d50767d70be0b50b97cc0bd7c40bc7c00bb7be0ba7bc01110a08b0091a51b71a936115b36315c46e23d26b016c7112562c08f6280a262601061f01c61703f61302a61104960f006a26000cc72e80002c10af15d0486bb0ff0040071b200800307c1b924a1b51331bb0030070091b112850c0a0bc502726601726924726512c25f12925d0b740d12d4110fd40b0fc41315340f1ea76605e9141e69181e79241e90ae15c3670b88801ed2612552632565d71075d10a15d30c35c80c25c00c15bc0c05ba0bf5b80c57db1067d50767d70be0b50b97cc0bd7c40bc7c00bb7be0ba7bc01110a08b0091a51b71a98690da46e23d26b016c7112562c08f6280a262601061f01c61703f61302a61104960f006a26000cc72e80003632c115c0480040076bb0ff00307c1b200850c24b1b924a1b51331bb0030070091b112854b154bc502726601726924740d16a26516925f16825d1084130db40b10341127040f26f2612552632569391b07a51f09531e492d26e5d71075dd1025f71015d10a15d30c30b000b5c80c25c00c15bc0c05ba0bf5b80c53670b87db1067e107d7fb0757d50767d70be0b50b97cc0bd7c40bc7c00bb7be0ba7bc0118801ed8690da10a08b0091a51b71a946e23d26b0160b300ac7112564c01e63201262c08f6280a262601061f01c61703f61302a61104960f006a26000cc72e80003632c10ae15c24740d0d840f12641114e26801725f2544130db40b1039532405d515e5d815d26525725d2517d915c7dc15b2671281b00081b31ae1b51511b924a1bb003bc51613693333671ec86c25b2612552632565d71075dd1025f71015d10a15d30c35c80c25c00c15bc0c05ba0bf5b80c57db1067e107d7fb0757d50767d70be0b50b97cc0bd7c40bc7c00bb7be0ba7bc01110a08b0091a51b71a986e1f546e23d26b016c7112564c01e63201262f04762c08f62a1006280a262601061f01c61703f61302a61104960f006a26000cc72e80003612c115b01d3650c435f1273610d93630fa3671a436900dbc526d1bb3325b80c57bc0110091a510a08b6ca15246e23d60f006a26000cc72e80002c11b71a91ef0b000b0af25078a26c77725353026b51d24e6df1676ca1521b60081b33311b11281b924a3671a41bb003bc5027266017269247,
0x11be10401410b2484630cb98216b96a0505d00fe5b82020b000b0af1a676b1a777e15976613a0b50922660e23bf10d8bf10c05a0ff05f1001071e146b29846929746729646529546129496e1bd5bc0c12110c32bd0bb4151ba5290c85241585110f921300105d0026d60c76d30906be0b650c018c1b03156613d6bb0c02c107c46e23d0b300ac7112564003a63201262c08f61302a2c301a109013a26000cc72e8000bc49195624171b30090c100520f05320d04520b04a20905220704471004300056756221221005f10028f3bc0193bb28e3b928d3bf1bb8c22013b70ca20800520f29320d29220b29120729071434b0580043c100f21300105d0023b50bc000c1a56751021005e05a0ff0193bb17c3b917b3b717a3bd1bc3c100f3bf1793b50bcc1b00c05f178bc507f00056756251021105c0090c300520f05320d04520b04a20704471004305e00405b10c0592018be10d8c31bb3be0e22670c12090c346b0c52bd0bb4151ba21300105d0025290c85110f946d1b946314dc1b03156613d50c0186d60c76be0b60b116f96f1776bb0c046e23d000bc49195bc5624172101b30090c101b2bb0242b90232b70222b50212b30207bc01110a0141070c22bf0c110509e98f0425dd03078b0e72bd0bb53110a5290c80ae00b6de10b6d60c750c0180b51576bb0c02c107c46e23d0b300ac7112563201260f0062c301a109013a26000cc72e800056746c4622671b30b00090c10193bf1bb3bd28f3bb28e3b928d8c220105800405b0c346b0c52bd0bb3b50bc46314d3b70ca3c100f05d0025290c85110f905f04396f177c1b03150c0186d60c76be0b656613d7110526bb0c046e23d000bc49195bc5624172102091b30090c301b2bb0242b90232b70222b50212b30207bc01110a01410528698734a1070c22bf0c92c107c62a10060f0062c301a109013a26000cc72e800052850d46b4622bc0c501b2bb0242b90232b70222b50212b30207bc01110a0141070c22bf0c110509e98f0425dd0300ae00b78b0e70b51572660e22bd0bb4151ba46d1b953110a5290c85110f93bf10d0b116f96f17750c01856613d6de10b6d60c76be0b68bf10c6bb0c02c107c46e23d0b300ac7112563201260f0062c301a109013a26000cc72e8000bc49195bc56246a4172102091b305b0090c32682b801b2bb2672b72662b52652b32647cd08e7df1057c50df7c108d7bf0de2c107c63107461f01c61703f61302a6110492c301aa26000cc72e80002be2bc1070c208d1060147c00a710b08c61302a109013a26000cc72e800056746c2bf1040c13491ba0c00006bb0c00081b30ff1b51311b71a81b93481b11300006bb1ba0c00be2bd0407bd0255630c091a3475bf28c97128b7c23465cd0e697f28a7d03455d43445682897163435c510f9771769281757c80519200e557628856e0625a017472428771c0949862867fa20046b0c946e23d64c01e62a1006230e461b05c61510ea26000cc72e8000bc49195bc50d41741240c40a2bf21020910505b0090be0172691ff2651b826317325d1722611fe7a503825f13c0b400b0af0c040f0a62670bf9380e35b90505d00355f603758602d96b1fd4110fd98208a9a803e7e00a50b116f7bc0a391413b46e23d26b0160b300ac7112564c01e63201262601060f006a26000cc72e800092992191b9195cc5c45be5bc5a156350d41741240c40a2bf1050090c028541602c56f1fc40f1264150d72680172610937733422631b726504125f07725d06140d12d4110fd40b0fc41315377b1b677e03341902b26b016c7112500092992191b9199155d15cc5c45be5bc5b85632660af0c03410ae00b76613a0b51570b300ac711250009155b850d2670b00090bf34078233f5290c86d60c71b20081b11716be1395111fb76b2840ae00b0b50922660e241533e1b733d1b933c91533b1b51703bf10d1bb0030b116f8bf10c0b300ac71125000bc49195d55bc56250d46a4172bc21020905b0090be00405903905b28372904f71428200057b56620905e05c0bd33a20600520f33920b3382093372130012111fa20d281000c1a3b505e0bc0081b516e1b72801b127f1b91b51b310b6d31386ef27e6f127d6df10a52402654027c54227b5300287d41377f027a7f2,
0x12651b84130ce9453550b40c82690d846e23d26b016c7112560f006a26000cc72e800050c40d0c81b258706046c08c2be01b2bd1c42bb0242b90232b70222b50212b30207e107d7bc01110a01410508a9830355d10ff77f06125c0172651c32631c22611c11071149800a85ce09592a20d92d20c98e1f65dc1b00b000b0af0c825f20e2690d826718193816a2c107c46e23d26b0160b300ac7112563201262601062504b60f0062c301a109013a26000cc72e800050c40d0b40c801b2bf0c92bd1c42bb0242b90232b70222b50212b302046a0fe7bc01110a0141071149800a896b1345ce20f5b905e10508a77c13e7670b798303525c0175d103b25f20e2690d82671812651c32631c22611c192a20d92d20c2c107c46e23d26b016c7112562601062504b60f0062c301a109013a26000cc72e800050c40d0b40af0c800b0af20f0b10635cf0a85e30eb98111499513f10601410b0fe46b35479035396b1345b90c810508a9830355d10ff77f06177c13e7670b725c01725f20e0b50c791512d2690d82671812651c32631c22611c192a20d92d20c46e23d26b0160b300ac7112563905662601062504b109013a26000cc72e800050d40d0c729e0b000b0af03b0b300ac7112500092c77e5d10b40ff27146c08c5620252be01b2bb0242b90232b70222b50212b30202bd1047bc0112c107c60f0062c301aa26000cc72e800096a46a10b0fe3520b000b0af05e0b300ac711250009147665b90b40c801d3671553650fb3630da36115035f1a386804800400736900d007009009156bc50152bc01b2bb0242b90232b70222b50212b30207bc0112bf0c910a01446a0a110503e1070cd4691134671124651114630cb4611109a903796a0505f70385b806b7a416879918276712925e01725d17240b0542671812651c32631c22611c193816a2690d80030ea6bb0c02c107c46e23d26b016c7112564c01e60f0062c301a109013a26000cc72e800050d40d0b50c700b0b50380b129e7a410877f06125c01726135125f35092d34f0af0555d00355f60375dc04298208a9a803e98e09e10401410b08c2be1c026914f2670e926520b2630e893905446e23d26b0160b300ac7112564c01e632012626010109013a26000cc72e8000c1a46c41640b1060c501b2bb0242b90232b70222b50212b30207bc01110a0141070c21050c32bd0152bf00ebc400cc1a00205c0bd05f18072129d2c107c60f0062c301a109013a26000cc72e800057b5725662090c10141050be10b08c2be0c520800520f29320d29220b2912072902bd0bb71434e5290c846d1b946314d8c31bb6d60c796f1774131533be0c11b20081bb003bc504600720810724d56613d1b917e1b717d1b51bf1b117140d12d40b0fc2130016be13950c01891413bc1b0316bb0c02c107c46e23d109013cc72e80009195bc56351041721005b0090bb01b2bb0242b90232b70222b50212b30207bc01110a0141050c32c107c60f0062c301a109013a26000cc72e80004622be2bc1060c52072b401b2b92062b72052b32042bb2037ee0cc7e00a57da1be2c107c64003a63201262c08f2c301aa26000cc72e80002be2bc1050c301b2bb0242b90232b70222b50212b30202bf08c7bc01110a01410529c99129b5df20a0ae00b78d2090b50922660e246b0c50b116f46d1b946314d96f1775bd0c153329a6e034d4151ba2bd0bb5290c86d60c71b20081bb003bc50461b917e1b717d1b51bf1b117100720856613d6be13950c0186bb0c02c107c46e23d0b300ac7112563417f60f0062c301a109013a26000cc72e80009195104173be2101060090c101b2bf0a32b52072b92062b72052b32042bb2037bd1fd7ee0cc7e00a57da1be10401410b2485620c198216b5d00fe91834c4630cb96a0505b82020b000b0af1a676b1a777e15952415876613a0b50922660e246b2984692974672964652954612942bd0bb5290c86d60c76d30901b20081bb003bc50461b917e1b717d1b51bf1b11710072086be13950c01896e1bd6bb0c02c107c46e23d0b300ac7112564003a63201262c08f60f0062c301a109013a26000cc72e80005bd5104174143be2101060090c101b2bf0a72b52072b92062b72052b32042bb2037c12997ee0cc7e00a57da,
0x104125d0615cf0a85cd0e65c904e5e90644130af3c100f77e03398111497f14297b05d99b07892c03b46e23d41902b26b016c7112563f02e62504b6230e461f01ca26000cc72e8000c1a5d159553e51c51041440e40c2be26826626025e1070b40af10628872428705a00405f18072129d05903972904f20800521300105d002000c1a57b57657251021020e20c20a2061290193bf1173b90d33b70ee3bd06e3bb0ae8f006f8ef06605a0043b50bc3c100f05d00205f214741213000c1a74259559257857253e20b0581280193bf1793b917b3b717a2100053bd06e3bb0ae2071c820f0ef20d0d48ef0667270837410ad05a0043b50bc05f2a23c100f21300105d00220b099209059000c1a74359559257857653e05810700520d18521117c3ba0193bd08220f06520706d3b50bc8d62127280393bf1173b90d33b70ee05f2a220b09920905957a0588f02a17420ac41602c92c03b5941014151415d00359460ed98206c5ea0817d502699c0ab5250917ef0296d309053f0fe1b20083651093631841b71671b50a41b111688c16d6de0985300287e009798f0424110d24130ce0020075dd03092509694505735f0ba0052490ae00b1b910436900d1bb0030070090b10360b506b40d0c8009018bc501552307953d0325c904e5370805e90645b905050d0403c100f2130012bc0c27d30ec7ed0d197b05d7e70d099b07896b0cd7bd05f40f11540b0e879603c78b02f7760cf76712b6bb0c046e23d41902b0b300ac7112564003a63f02e63905663201262601062504b61f01c60f006a26000cc72e8000c1a2be26826310705910615a36624a000bc41b90081041c04171c746d2a0000c1a99d9475942be26810115a36624a1b80081b31401bb0036ec0aa000bc453f36436235e1b61b41b00080030fe1ff26801725f16826516926321126121025d10826b016c711250007a45a12660a11f854a106210005213001c1b00cbc50460071a02091f720f13620d0e120b13520716c00074e50c08c15426601725d1087a50760af05e7671b32631015b813426510226110026910346b29fc1b00cbc504625f13c40d0c854a1060071a04691134671124651114630cb46111046e23d26b016c7112500096b50c1060b505e00521118320f05320d04520b04a20905220704471004c05800405b07e8fc24c54a10650d13a26601725d06177e1b15d116b9831ac46c08c7671b35b813496a0fe5620255a103457b16005f0c62be01b2bd1047d507625f1827980a12bb0242b90232b70222b50212b30207fb0757bc01110a0143c100f21300105d00210503ec1b00c9a9037261100265102263101bc50465f70382c107c46e23d26b016c7112564c01e62601060f0062c301a109013a26000cc72e80007a546a4684664644624602681060b50ae00607612f3650c41b60081b12451b32581b52421b915a36624b1bb003bc50460090180070696bb0c000054a50c1060052111f820f13620d0e120b1352091f720716c74f27405800405b07e8fc24c54a3572bc0c32bf1745a11ff7a50385f60377fa2009a803e10401410b08c46d3565632737671b33c100f21300105d0025b81344691134671124651114630cb46111005f1c646e23d64c01e109013a26000cc72e8000c1a96b46a2691060b510308c2be01b2bb0242b90232b70222b50212b30202bd1047bc0112c107c60f0062c301aa26000cc72e800046c46a46846646446246010b08c1ac57b16046c08c2be01b2bb0242b90232b70222b50212b30202bd1047d50767bc01110a01410503e9a903798216b5f70385d01b17a416977f0412c107c46e23d64c01e62601060f0062c301a109013a26000cc72e800046a4684664644624602651060b51021f65dc27298f1b258706046c08c2be01b2bb0242b90232b70222b50212b30207e107d2bd1047bc01110a01410503e9a90375f70387a421178b02f2c107c46e23d64c01e63201260f0062c301a109013a26000cc72e800046a4684664644624602631060b51010a17a42107991c500046a4684664644624602611060b51000a146b29f1070cd4691134671124651114630cb46111096a0505b806b7671297a416879918225e0172671812631732611fe25d1724110a940f0a640b05493816a,
0x196b0cd10607625f13c40d0c746e23d26b016c7112560f006a26000cc72e80002680b507600520f05320d04520b04a20905220704471004c05800405b07e21107f8fc24cbc400954a0690060764691134671124651114630cb4611100af0965c93629240d24101733c100f21300105d00205f0c656202546b0c9c1b00e5a10342be01b2bb0242b90232b70222b50212b30207fb0752bd12d7bc01110a01410503e9a90375f70387a421196a0505b806b7760cf76712b26201726713450c0fd26110025d0c826510225f13c40d0c72c107c46e23d26b016c7112564c01e60f0062c301a109013a26000cc72e80002681060b50760c82be01b2bb0242b90232b70222b50212b30202bd12d7bc01110a01410503e9a90375f70387a41082c107c46e23d64c01e60f0062c301a109013a26000cc72e800025d1060b50c81570080070050488690da36900d0070090030eabc50276bb0c000050d2670b513400520f05320d04520b04a20905220704471004c05800405b07e21107f8fc24cbc400954a0690060760af0335d01b15a103456202505f0c67fb0757bc01110a01410503e2691034691134671124651114630cb4611109a903796a0505f70385b806b3c100f21300105d0027a410877f0617670b746b0c9c1b00e46e23d64c01e60f006109013a26000cc72e80002bf25d1060b50c80c750c0c800040d0c710246936146b0c946524146323f46123c4672432be134cc72e80002651060b510210046b0c92be01b2bb0242b90232b70222b50212b30202bd12d7bc01110a01410503e9a90375f70387a42104691134671124651114630cb46111096a0505b806b76712a2c107c46e23d64c01e60f0062c301a109013a26000cc72e80002611060b510001b2bb0242b90232b70222b50212b30202bd12d7bc01110a01410503e9a90375f70387a41692c107c46e23d64c01e60f0062c301a109013a26000cc72e80002be2651060b51340172670a026512c26312b26112a25d0b776606b5b905096b05e46e23d26b016c7112500050c26825e1060b50fd1c60b424740d0d840b14f40f12641114e4131a2c7112500041726905f0d805e1070cd96a0505b806b76712a26001725d1722651b82691c625f13c2631732670920b400b0b11669240dd5721804153604110fd40b0fc4130af92c21b57a35f72135e0af05593907a91413b58721a56204340d0c873418b72906571105346e23d26b0160b300ac7112560f006a26000cc72e80005dd5c850c41720f05f0fc2768801cd6d30dc1b00081b91041bb0031b31ae000bc45253611b61b40080050fb15536601d3650fb3630da36115035f1a30008693680da15600812dbc50150002bd10b12d0a32be0c27bd05f60f006a26000cc72e80005632bc10713135d7fb1745a135c9a90375f71cc46e23d64c01ea26000cc72e80009524172bf1070af13015600812d10a0141070abbc50157ef02964003a109013a26000cc72e800099c53e2bd10412f01725d1cb2630cf2670f22611c525f18226518a7891437770967980f178f1890ae00b2692470b512f93c2a958a35b9361ca58435a4130db9240dd5721807212a473935973335840f2a50b12a84110fd40b0fc91413b95312e5620435a111971118340d0c874e08c5ea0815db1c95e12a75c904e51d18853521952f1185b905050d04099c0ab98d2189932a697b05d7cd08e7e52177df10596b0cd7bd05f10601410b12d00917805e1793be0193b51fa1050cc3b717a3b917b3bb17c3bd1bc3c100f7ef029c1b03141514146e23d26b0160b300ac7112564003a63718763107461f01c60f006109013a26000cc72e8000bc494753e4172bd2110db0c750c0c840c13c25e0172611fe40f2a52651b825d1722691c626317326709226b016c7112500094741441241040a0b505f12f01d3671553650fb3630da36115035f1a38680480040070030ea50c1c436900d0070097bc0116bb0c060f006a26000cc72e8000bc42bd10b00812d17905f1803be0197212a43bb17c3b917b3b717a3bd1bc3b51fa21012920b12820f2a320d2162072157431075790f092b20f0591065930705771755730dd57a05841602c4110d29450579291b692509640b0e879603c77c18677a1b77760cf262017265,
0x17670a05300e753d08553721d57717578a0f377d09a79703679106392921c5dc0420b000b98e09793907a0af1087e102d5870c136900d1bb0030070095cf0a85790725cd0e659303d5c904e57308458311e5e90645e30eb5630a341602c21300140b0e940f11c41111b41311abc50279811147d30ec97f1427ed0d197b05d7cd08e7dd11d99b07899513f7bd05f41509fc1b00e40d0c76bb0c046e23d41902b0b300ac7112563f02e63905663201262f04762504b6230e461f01c60f006a26000cc72e80002bf2671070b40a018f20800572708320d21620721505a00474310705911321110021300105d002c1b00c000bc459559257857653e20e20a1b305e11306e3bc0198ef18e3bb1857400d420c0052072b03bf1173b90d33b70ee8f02a12111003b50bc3c100f213001209059c1b00c7420ac000bc459559253e20e20a1b305e0591130815eb1d099c0ab9471c77ef05b46e23d64003aa26000cc72e80007985944172bf1070b111236d8e336c3be0193bd2ae05800405b0863c100f05d0023b50bc3bb1cf3b91ce3b711f73418b000c1a58658253120f05e10218d8e318c0580043be01905b2af3bb1cf3b91ce3b711f3bd2ae7382ad20e0052091025310986df0a41b40081b725920d0cb20b0c82071113b50bc21110005f0fd2bd36b1b30901b10dc3670b86d20918801f952414577e0ff5d003598206c92d0587d501f57b0c15111fb76b36a5dc1b05bd1bd96f1e158b3690020070052495232ac57717553d08553721d77d09a92921c7970367910630b000b0af1101b91049380e374e08c00901841602c5cf0a85cd0e65c904e57308458311e56b0d55e90645e30eb5670a75651445630a33c100f21300105d00250d13a36900d1bb00300700941509f98111497f14297b05d7cd08e7dd11d7e52177c50df99b07899513f7c108d7bf0de7bd05fc1b00e7670a040b0e940f11c41111b41311abc502740d0c76bb0c046e23d41902b0b300ac7112563f02e63905663718762f04762601062504b6230e461f01c61703f61302a61104960f006a26000cc72e80005872bf2671070b40c12ab7122aa05a00405907173506700058756420705e05c11128371428205a00405918d8e318c3be17021110005d002c1b00c000bc45875665302091b505e10200521118320d04520b04a20905220704471004320f0fc0005dd5c856250c4172bc21205f0fd00521118320d04520b04a20704471004320f0fc05e0fd2090c1213001000c1a5dd5c858758257b57657256a56656456251050c4170c11292070fd20f10220b0c820d0cb05d002211100000c1a58758257b57657256a56451005e0fd0052070fd20f1022090c157a11021110020d0cb20b0c805f1195a012e95213057308458311e56b0d55670a756514421300105d0027cd08e7dd11d7c50df7c108d7bf0de62f04761f01c61703f61302a611049a26000cc72e8000c1a74f5874172bf1070af11003598206c5d103b7d501f92d05846e23d626010a26000cc72e800057a4172bf1070af11003598206c5d103b7d501f92d05857b0b758610857308458311e56b0d55670a75651440080072be0c25631310050482bd0400030ea50c0a00ae00b0b12028690da41602c5b9050c1b00c36900d00700941509f7cd08e7dd11d7c50df7c108d7bf0de96b0cd7bd05f40b0e940f11c41111b41311abc502740d0c76bb0c046e23d41902b0b300ac7112562f04762601061f01c61703f61302a61104960f006a26000cc72e80007672671070b40a00052070fd20f10221110020d0cb20b0c805f0b721300105d0022090c1000c1a58758257b57256a5665645620090b70425dd05598e09793907a7e102d46e23d632012a26000cc72e80005864172bf1070af10836873036705a00405903972906500058257b20f05e05c10217a3b60193b917b3bb17c3bd1bc3bf1793b50bc3c100f000c1a21105e10000405903905b2ab72906d7122aa00057b56420705e05c0fd36672036505a0040590717350b000058757220d05e05c0cb36471836305a00405907173505a00058756a20b05e05c0c800520f05320d04520b04a20704421117871004300056221220805f0090b713450c0a026601726512c26312b26112a25d0b776606b5b9050,
0x1bc501540d0c76bb0c046e23d41902b26b0160b300ac7112563f02e63905663718763107462601062504b6210f861f01c61b05c61919161510e61302a60f006a26000cc72e80002bd2682641071061827980f15ea08199c12f53f0aa6ed1471b40081b30906d20915240267d406c9830355d103377f07725e01726302f26106a25d09b78a0305dc04298e0971050a57e102853116d1b111235f0ba0020071b70c41b91040052490090180ae00b52307953d03251f19653708051719552f11851314950d04036900d1bb0030070092670c10b50760b11287d30ec7ed0d17cf1947e70d07c71937df1057c31927bd05fbc501588d1096bb0c046e23d26b0160b300ac7112563f02e63905663201263107462601062504b6210f861919161510e60f006a26000cc72e80003652bd2682641071291e297610f5c407377212125e01725d1cb26303c26114a7892217970367910635db1c95e90645e30eb2670c198d21899b07899513f46e23d26b016c7112563f02e63905663107461b05ca26000cc72e80002682641070b11283738743726c61201b20081bb0031b91041b5133000bc45183631b61b00080031141511b40081b31ae1bb0031b9104000bc43611b61b00081132b936201d3611f53652ba3671d188b2b88732b686f2b587b2b76dc2b46c42b36c02b26cc22000052e51e51651236835e1b100311201d3671d13652ba3632b93611f588b2b887b2b78732b686f2b56dc2b46cc2206c42b36c02b21b00081b51121b30c11b710735f0ba0020071b910400524900901852307953d03251f19653708051719552f11851314950d0402bc0c22bf0a036900d1bb0030070097d30ec7ed0d17cf1947e70d07c71937df1057c31927bd05f0b5076bc50276bb0c063f02e63905663107462504b6210f861919161510e60f006a26000cc72e80002682671070c10193bb1853b921f20c00520b0997420ac5941019461d02111003b50bc3bf1483bd0823b719020f06520904f20706d05f0438d621272803956304c0580c10b000b57a0580af03392c0ff5ea0815d003599c0ab98206c7ef0297990f27d502677f14553f0aa5250910020070052b17110fd00901851121e50d0402bc0c241602c3c100f2130012bf0a041509fc1b00c0070090b50767c108d7bd05f40b0e940f11c41111b41311abc50276ed1406d30906be0b640d0c76bb0c046e23d41902b0b300ac7112564003a62601061302a60f006a26000cc72e80002682671b31070c106e3bc0198ef18e3b711f7400ef20e0052090593bf18c3bb0f53b90b220b05a2070673b50bc7420ac20d0cb8e218d73407105f0432110db59410158607a56304c5730dd5930709461d09380f30580c19251669450f40b000b0af0305ea0815dc04299c0ab98e0977990f27ef0297e102878b0e753f0aa5310980020070052497110fd00901852307953d03253708050d0402bc0c241602c3c100f21300105d0022bf0a041509f5c904e5e9064c1b00c36900d0070090b50767d30ec7ed0d197b05d7e70d099b0787bd05f40b0e940f11c41111b41311abc50276ed1476df0a440d0c76bb0c046e23d41902b0b300ac7112564003a63f02e63905663201262504b61f01c60f006a26000cc72e80002682671b51071123716ea37089814636601d3650c436900d0090183610d935f1273630fa6bb0c0000bc453c50c1b700310718321000520f05320d04520b04a20905220704400071150c2120fd00405b06205f04371c09471105220800520b12820f2a320d2162072157431075771752110db5941019461d05ea08199c0ab7ef02953f36f5790f092b0955cf0a898111492921c56313b9152a85730dd56f0e55930702bc0c241602c21300105d0029251669210b19450f42bf0a041509fc1b00c5cd0e65c904e5c510f5e90645b90500b507640b0e940f11c41111b41311abc502797f14297b05d9771e299b07896b0cd40d0c746e23d41902bc7112564003a63f02e62504b6230e461f01c61b05c60f006a26000cc72e80007982682671070b10580c11280590ac74309920a11359411220f10205f0fd7990f253f0fe1b20083651093631841b71671b50a41b111688c16d6de09835f0ba0020071b910400901850d13a2bd36e0052495232ac,
0x136601d35f12736900d0070093650c43630fa3610d96bb0c0000bc453c1b700808d0070030910051246d30906c61201b20081bb0030070091b9104000bc45255181b61b41b00080491290081046cb2bf1b803f1b108d92737d5cb37c36900dbc504900311197d23e40b0e877837b4110d29250967760cf58602d7e00974130ce98f0429450575dd0305c904e5e90640ae00b5631312be0c20b507697b05d99b0780b11282bd10640f11579603c78b02f46e23d0b300ac7112563f02e6320126210f861f01ca26000cc72e800026826426310703f37a51e37941402c4171106cc22074e08c50d0488690da00400736900d007009009129bc5049c1b00e6cb2be40d0c76bb0c041902bc7112500092692458756241241040e40a2bf1b11070af00208d0355d103b98206c92d0587d501f57b03905800405b06205f04372904f71c09471105220800520f13620d0e120b13520716c74f11056f05121300105d00256313141602c7c9122c1b00e2bd01541512321107f40d0c746e23d41902bc7112562601061b05ca26000cc72e8000bc558741241040e40a2bf1070af04922241402c41705892c03b5d003598206c7d501f57b0b752513800800700504850c1145651449291b6007009bc51616d21976ce2bd1b612a5cd0e697f1425730847cd08e56b0d57c50df5670a77c108d7bf0de77a1b758602d7e00974130ce98f0424110d29450575dd03092509658311ec1b00e0ae00b5631312be0c25c904e5e90648690da0b50760b11282bd10697b05d7dd11d99b07800311140f11540b0e879603c78b02f7760cf40d0c76bb0c046e23d41902b0b300ac7112563f02e63201262f0476260106230e461f01c61703f61302a611049a26000cc72e80003682682642631b81b010703f3781b20081b513336201d36714636516589913253d1d241402c41711035f0ba6cf11474e08c50d04836111300400700912958602d7e00974130ce98f0424110d26cb08b9291b69450575dd030925096c1b00c1bb0030070090ae00b5631312be0c25cd0e65c904e5e90648690dabc51610b50760b11282bd10600311140f11540b0e879603c78b02f77a1b77760cf97f14297b05d99b07840d0c76bb0c046e23d41902b0b300ac7112563f02e6320126230e461f01ca26000cc72e80003682682642631b81b61b010712a37741402c41705892c03b5d003598206c7d501f57b0b757308456b0d55670a756514458311ec1b00e7cd08e7dd11d7c50df7c108d7bf0de51c1d340d0c746e23d41902bc7112562f04762601061f01c61703f61302a611049a26000cc72e80009246ca58756241241040e40a2bf1070af00912937641402c5202bc417110004007c1b00e74e08c00901840d0c76bb0c041902bc711250009286cf58750c41241040e40a2bf1070af0060021141476ec0aa1b400853e1411b30901b10dc9460ed6d20915ea08152422299c0ab92c03b7ef05b5d00355950ac98206c0580047d501f05b06257b0bd74305971c0942080052071111b71071b91041bb00353d1d2bc512320f22341402c41711020d0cb20b0c821110058602d05f0437e00977110fd4130ce98f0424110d221300105d0029450575dd03092509657308456f05156b0d55670a7565144c1b00e0ae00b5631312be0c25c904e5e906474e08c0090180b50760b11282bd10697b05d7cd08e7c91227c50df99b0787c108d7bf0de40f11540b0e879603c78b02f7760cf50d0ea40d0c76bb0c046e23d41902b0b300ac7112564003a63f02e63201262601061f01c61b05c61703f61302a611049a26000cc72e80002682642631070031111062bf16057a0585941c741602c4110d292509640f11540b0e87760cf2620172611c59460ed7980f15ea08199c12f53f0fe1b52bb6e33754152224130af25f07725d06192c03b77e0335d003598206c1051377d50265251f98903748810b836601d3631145352197e52173651293611131b71071b111235f0ba0020071b910400524900901852307953d03251f1965c904e51d1885190b353708051719552f11851314951121e50d0400ae00bc1b00c36900d0070092670c10b50767d30ec7ed0d17cf19497b05d7cd08e7c91227e70d07c71937df1057c31927c108d7bd05f0b1128,
0x103753002895312e0b5076009018bc50157d41377ee0cc9a803e7e00a55a11192690d874e0e16bb0c046e23d0b300ac7112564c01e64003a63905663201262601061b05ca26000cc72e800050c4172bd20d10505f0de01d3631843670b888c1d88801cd6df1166d30dc3610fb1b00083651ee1b71528792cf6cb2ce51d1887cd1f497a04e5c80fc1b50e01b31206c71245190b37c917697610f5c40b19200e556e2cd71d3890040070b000b35f0ba0030b90af1cc1b910436900d1bb00300700952402653e0295f60375300285dc04295312e0b5076009018bc50157d41377ee0cc9a803e7e00a598e09e5a11192690d874e1366bb0c046e23d0b300ac7112564c01e64003a63201262601061f01c61b05ca26000cc72e800050c4172bd20f10505f0db0d841602c40b14f40f12641114e4131a24150d740d0c741902bc7112500026905f0d80db21000520d2cc20b2132092cb2072ca73a2c974021458d22c59307020f0fc41602c4151419460ed5dc0425ea08198e09799c12f7e102853f0aa5310986ed1476df0a41b40495240267d406c10508a9830355d103393f19b9450570ae00b1b11120020070b12c835f0ba2130010052494132c74112c640f2c540b20b79604d7900877862c477f0411b9104c1b00c36900d0070091b708d009018264106bc501552307953d03251f1965c904e5190b35370805171955e90645131495e30eb5d91e550d0400b50762bc0c252f0da7d30ec7ed0d17cf19497b05d7c91227e70d07c719399b0787c319299513f98b1a17bd05f40d0c76bb0c046e23d41902b0b300ac7112563f02e63905663201262f04762601062504b6210f861f01c61b05c61919161510e60f006a26000cc72e80002be26810705f0c312d10a0142bc01a109013cc72e80002be10610407c00520d0d420f22b2071d720b19a2090947410ad73b0b471d06205a00459303d56f05158d09c21300105d0022111007ed0d17c91227e70d063f02e63905661b05ca26000cc72e8000c1a2bf10705e0580240081b31401b50a41b11166ec0aa6de0980020071b708d1b910400901b5323888e438700524952f02253e11753d1d652322a3be0193bd06e8ef0668d52c359303d5790727ed2297d322899a0645301d59800a85e80369380f35ce09a79603c78b02f77c18626201726508726114a5371d425d1993b70ee79106393f0b541715f8f006f5e30eb0b000b58819859405b5dc0429952270af0207e22c27ee0cc98e09e1040141070d03bb0f53b90b27e609c7c40d58e20f658c0b456a0c805a00426709f10b07d3c100f05d0020b507636900d1bb0030070090590717e00603b50bcc1b00e2690d7bc512374309973a14b73722673505a46e23d26b0160b300ac7112564003a63f02e63905663417f63201262504b109013a26000cc72e80005874152bf25e20b05e0233865843857df2c198c1c95da3848e03830b000b0b50760af0202690d793622546e23d0b300ac71125631074a26000cc72e800052f4153bf2bf10505b02238271728905a00405903972906d00057b56820705e05c02101726504125f07726302f26106a25d09b26709f77e03378a0300b50765d00355dc0422690d798208a98e09e46e23d26b016c71125632012626010a26000cc72e80004151050af0203811b00081b73801b537f6e129a1b91b51b310b6dc2c06df10a00053353152e1ba00901b01b2bb0242b90232b70222b50212b30207bc01110a0141050c32c107c60f0062c301a109013a26000cc72e80002be2bc10601a1057de1182bc0c2631074a26000cc72e800052f2be1070da2bb6e337e0040070030986df0a40005345311b50080060cf2b10040070030aa6ed1406be0b600053f5101b30080060b71bf1b40081b11711b310b1b917e1b717d6df10a6be1390005315101ba00908e03f2620172611c526504125f0777980f177e0335ea0815d003599c0ab98206c7ef05b7d501f5950ac57b03905800405b06205d00225d2242670c156f051c1b00e7c912274305972904f71c09446e23d26b016c7112564003a62601061b05ca26000cc72e80004162bf2682091070af05e03f0488690da00400736900d0070090030ea6bb0c0000bc450d00804810750d0ea002007005132898146,
0x1cc72e80007e71070d0227639056a26000cc72e80009957e71051222a6637187a26000cc72e800099310711d394637187a26000cc72e80009937e510511439363417fa26000cc72e80009907e210711129c63417fa26000cc72e80009901051102c263417fa26000cc72e80007e210507d07d632012a26000cc72e80007e110b012097632012a26000cc72e800098e7e010709709e632012a26000cc72e800098e10509e0a5632012a26000cc72e80007e01050a5218631074a26000cc72e800098d1070742c1631074a26000cc72e800098d7df10510f1a162f047a26000cc72e800098b10704711d62f047a26000cc72e80007dd10710e39262f047a26000cc72e800098b7dd10508f1be62c08fa26000cc72e80007da10506c06c626010a26000cc72e80009827d410701008a626010a26000cc72e800098210508a137626010a26000cc72e80007d41050ec0ec62504ba26000cc72e80007d310704b22862504ba26000cc72e80009817d31050f828a6230e4a26000cc72e800097f7d11050e41946210f8a26000cc72e80007cf10705d05d61f01ca26000cc72e800097b10701c1f461f01ca26000cc72e800097b7cd10510712261b05ca26000cc72e80007c910705c17661b05ca26000cc72e80009777c9105105193619191a26000cc72e80007c71070fc19261510ea26000cc72e80007c31070eb28b61510ea26000cc72e80009717c310502a29961302aa26000cc72e800096f7c110501101160f006a26000cc72e80007bc10b0060cd60f006a26000cc72e800096b1070cd05f60f006a26000cc72e80007bd10705f1fd60f006a26000cc72e800096b7bd1050c00186bb0c000050c0090180ea6bb0c000050d0030ea03746e23d0009a95f603708146e23d00099d5ea08106446e23d00099a5e90640eb46e23d0009945e30e82a746e23d0009925e10e629b46e23d0009915de0de04246e23d00098f5dc0421c946e23d00098c5db0db1e546e23d00098a5d90c303546e23d0009835d00350a846e23d0009805cf0a80e646e23d00097e5cd05004e46e23d00097a5c904e10f46e23d0009765c502c28c46e23d0009705bf02b1bd46e23d00096e5bd01705046e23d00096a5b901602c40d0c741902bc7112500041641441241040e40a01401726b016c7112500026826626426226025e25c013014109013cc72e800010a10610400b00b0b300ac711250000b40b00ae00a0081b12d21b71971b516e1b91b51b310b6ed2d16d31386df10a00053f5335315251ba0090a207c2690d80002be05f07c0081b52691b127f1b93911b72801b33906d538f6f127d6ef27e52638e54027c54227b0080481bb0037d638d7f027a7f2279bc501510407c2bc01a50c0db1070c36442786422776280a2a26000cc72e80002be26805f07c0081b71641b11f31b50e01b31206d11636c71245230795190b37d32287c91769800a897610f5ce09a5c407377c14c77212125e01726106a25d09b78a0f393907a58721a73438c21000520b2132092cb2072ca74021426708526504d26303c5930707970369450f40b000b0af1cc95312e20f0db20d0de4161c046d38b5e906499b2297ec03200400753c0df2130010030b952402653e0295f60375300285dc0421b9104c1b00c36900d1bb0030070097d41377ee0cc9a803e7e00a598e09ebc501510407c2bc01a0b50765a11191070c32690d874e08c0090186bb0c046e23d26b0160b300ac7112564c01e64003a63f02e63201262601062504b61b05ca26000cc72e800050c2be05f0db11336001d1b11af3631336c60e01b40df36714636516589913200400735f0ba0030b91b708d1b910436900d0070090090186bb0c0000bc453f53c53152550c0df0081b31401b11166ec2d06de1d889b1b488d18436201d3671463651653610fb89913200400735f0ba0030b91b708d1b910436900d1bb0030070090090186bb0c0000bc453f53c53152550c1b40df01d3650c43610d91b60081b122e3671ad3631f26e522d8931625370807e72279940eb5e20b593e22c58c2c91b50e01b31206c71245190b37c917697610f5c40b19200e556e2cd73b2cc71d38a0040070b000b35f0ba0030b90af1cc1b910436900d1bb00300700952402653e0295f6,
0x105e05b02a1cb78922125c01326708526504d26303c7970365e906499b1277ec03253c0df50d0480090a252402653206853e0295300281bb00326109325f1217d40ec7e207d7ee0787e00a5bc50157730730005e05da5c42bd2681050b105001326114a25f14c26303c2672302651db25d1cb79106377d09a7970367892210b000a0af02b5cd0505d90c398b08f97f0e47dc3a27d03a15c904e97b1077cc18852c3a051139f5202bc51c2ce88825a86d1ec6ce2bd6ca1526bf17d5e30e85db0db99512298d10f7e60807de1185cf0a85e906453616252e2d59810f899b1278921ad88a1d17d20797ec03236601d35f0ba52216353c08d3650c450d0480040070090a20030983630fa3610d9c1b00c36900d1bb00300700952402653206853e0295300281b92d40b5076bc50157d40ec7e207d7ee0787e00a56df1676d01640002bd2681b710505e05b02b01a2bf03d2bd0327ed12799a0645e80579440705920668ee0ae3ba0193b70ca20800520d0cb5730dd3bd39e3b939d92509620f22b20b14b3bf23473b0b48e923358d22c93f19b79021d7762d379608520723253c0df73323150d0485851ca0090a29371431bb00358607a5300e753220953e0f21070c1788230524145bc50274160142660134130af26504125f0774110a940f0a640b05426302f26106a25d09b92c03b77e03378c20a7980f193805578a0305d00355de0de5ea0815dc0422111003b50bc3c100f21300105d00298208a99011099c0cc98e09e415020000c1a5e25da5d85cc5c853752f52d52151d5102681050af05e05b02b0b836601d3631848801cd3610fb36510988c1d86df1166d30dc1b002a35f0ba50d0481b91040040070090a20030b952402653206853e02953002836900d1bb0030070097d40ec7e207d7ee0787e00a5bc50150002bd2681b61b410505e05b02a0193b70ee3b90b28f006f8e20f674309973505a20a0052090bd56722f9192842072b05941c776a1fb3bd06e3bb0ae20f0ef3bf1da8ef0667410ad8cf1d920d0cb5930705730dd94505792509657a05858607a7960857762d34160142660134130af26504125f0774110a940f0a640b05426302f26106a25d09b92c03b77e0339460ed93805578a0304150200ae00a0b10c75c904e97b1077cc18851c2cf5bf02b8781ee97102a5bd01796f0117c021e36401d3631b489a2d07c214951239c5100b76ed1406c039b5e90643670b85c502c99b1278801cd9771057ec0326d30907c80b353c0df35f0ba1b200851804936111350d0481b91040040072111003b50bc3c100f21300105d0020090a20030b9c1b00c36900d1bb0030070095d003552402653206853e0295ea0815300285dc0420b5076bc501598208a7d40ec7e207d7ee07899c0cc7e00a598e09e0002bd2681b61b41b010505e05b02a39a76d39925c01326708526504d26303c7970365e906499b1277ec03253c0df50d0480090a252402653206853e0295300281bb00326109325f1217d40ec7e207d7ee0787e00a5bc50157730730005c45be2bd2681050b10c70be40d0c7000bc49195bc50d41741240a2bf21020910505b0090be24740d0c700041241040e40a2690b4137398cc72e800046d2bf10a1340c9cc72e800046b2bf0c9397cc72e800046b2bd10a1250d7c711250004152690d71a2c7112500041326913014ec7112500041126912e126c7112500040f26912614fc7112500040b26912c09fc711250004152670b409f11ac7112500041326711a11bc7112500041126711b11cc7112500040f26711c0e9c7112500040b2670e92c7c711250004132650b412b2c6c7112500041126512a2c5c7112500040f26512920bc7112500040b265115115c7112500040f263075396c7112500040f2610b401e07564c01ea26000cc72e80007fb10b00003e64c01ea26000cc72e80009a810503e20064c01ea26000cc72e80007fa1050ab0ab64003aa26000cc72e800099c7ee10703a39564003aa26000cc72e800099c1050cc0cc64003aa26000cc72e80007ee10507807863f02ea26000cc72e800099b10702e0d163f02ea26000cc72e80007ed1070d122963f02ea26000cc72e800099b7ed10512713f639056a26000cc72e80009951070560d0639056a26000,
0x110005d00205f047c1b0310005bc56756351041705800909022425c01325f3a926101e0b507626711c265129263075000c1a41640f3bf26820901e1669240d20b000a0af0559390a90005dd5c84110b408f13740f12641112e41313000040a2690b405d01440b12c40f12641112e4131304150d72680760004160b505c01326109325f14c26504d26303c77307377d09a79703626709f0b000a25d2240b50762690d70af02041405c40b0c54170505e906499b1277ec03d5920668ee0ae3ba0193bd0823b90d35cf0a85c502c8d607b8f006f9810f897710557a01f59405b3bf10d7d20727c80517d40ec7ee0788bf10c57808356e06246d13410400b05a00410b0063c100f05d0027bd0253b70ca3b50bcc1b00c74305972904f72618f71c0942be02b10702405f047000bc456250d20905805001440f11c41111b41311a2660e246b0c9211100c1b00c2bd02a2be02b05f047000bc441641440a3be05805c0be5bd01796f0114130af91822f7c00a792c21b5660bd40b05457a01f9380e37d40ec58608610400b05a00410b00621110005d0027bd0252be02b10702405f047734089008048c1b031000bc456250d4172090580500901b20081b10dc0006d31ba1b81b61b404911974e08c50d0480091785a0174bc507f2100052073a820d3a720b3a67fa0ab20f18b20908973521a7373a57291dc57a01f58819858602d7d40ec7e207d7e00a510400b21300110b0c6c1b00e1070242be07c00005f058047048bc507f00917821000550c0fd20f05320d04520b04a20905220704471004305e024213001c1b00e5630a32be02b7bd05f0001070580240fd7100435630a350d04005e0247bd05f10600b10502a213001c1b00c2be02b10b12dbc50150002bd05802a0165b806b96b1030b413776719c40b12c40f12641112e41313026802a5630a37bd1c405a00410702405f11974e08c50d04805d0020090a2c1b00c1bb00352402653206853e0295a01745300282be02b46b12510b12dbc50157d40ec7e207d7ee0787fa0ab7e00a50002bd10505802a08c74f09d50d0485a10a10090a27a503852402653206853e0295f60375300287d40ec7e207d7ee0789a803e7e00a510400b1070472670920b413740b12c40f12641112e4131304150d726802b05a0043b50bc05d002c1b00c1bb00310b12dbc50152bc01a05f07c0002be05802b3a43b80193bf0d63bd2d83bb2d73b72d68be0887110fd56219c3c100f21300176606bc1b00c5b901650d040bc50150b413740b12c40f12641112e41313096b0cd7bd05f0003b42bd26910705b0470c210601a0002be2bc01a1178f006f3be17074305920800520d0d420723220f2ad20b3a37410ad7332317392af5930705851ca58b2a94160144151415941019460ed5ea08199c12f53f0aa6ed1471b40495240267d40109830351b111293d1899450579371435d103335f0ba0ae00a0020071b91040b12c81b708d00524900901841312b41112a40f12940b11579604d78e18a7881db7862c477f0415230795db0db53d03251f1965e10e65190b35370805171955e90645131495d90c350d0402641067d304b98d0747ed0d17cf05d99311d7c905c7e70d07c70fc99b02e7c30eb98b04752f0da7bd05f10600b10502a05a00421110021300105d002c1b00c36900d00700905f07c10b12dbc50150b50760002be2bd26805802b1012bf05b59506f8f10ee3b60193b90b28e20f674309973505a20a0052072327332315851ca93714378823020917020f0ef20d0d43bf1d63bd06e3bb0ae7410ad8ef06659307094505758607a7960854160142660134130af4110a940f0a640b05426302f26106a26504125f07725d06192c03b9460ed93805541502078a03077e0330ae00a0b10505db0db98d10f7de11852e2d55e10e699311488a1d17e421936601d36510988c1d83631335c502c9771057c80b33611135181241b11af5340cf6df0a46c60e01b402a1b702b5e906499b1277ec03253c0df35f0ba50d0481b91040040072111003b50bc3c100f2130010090a20030b9c1b00c36900d1bb0030070095d003552402653206853e0295ea0815300285dc0420b5076bc501598208a7d40ec7e207d7ee07899c0cc7e00a598e09e0002bd268105,
0x111f3bb1cf3b91ce7400ef73418b72906520e00520d05020b08b20702120901105a0042111003b50bc3c100f21300105d0022be02b10702405f047008048c1b00c1bb003000bc450d0580110a17a50382670920b405d41502026802240b0540b115f9380e341608b7c40d556a0c85d00355de0de5ea0815f603758602d5dc04298208a99011099c0cc9a803e7e00a598e09e10400b10b0007fa0345a009d74e13505a00405d002c1b00e2be02b10702405f04700020b1ba05800908b02f26201378a0f326711b9390a94100144130f726508740f19e26109393f0b57910639210b177307341502325d1990b002225f19f26905d5c502c5e30e85d00355de0de5ea08158602d5dc04240b0c597710599512298208a99011099c0cc7e00a598e09e46d13410400b10b0007fa0347e609c7c80515a009d58c0b456e06205a00405d002c1b00e74e13573a14b71c19a2be02b10702405f0470b505c00041620b1ba05800908b09f26601341401426318625d13e4130f726508740f19e26109325f12177d09a93f0b57910639210b17730730b002226905d41108f40b0c50b505c4170755762e08d22df5202de6cf3ae5c904e97b1077cc0845721d98ce1da51c1d36cb2be5c502c9771057c805156e2dd8ca2dc5182db6c71af1b00081b91b51b310b5662da8c22d951008e6df10a5680211b71971b516e56210c6d313853018c8be10d5241483be0193bd0823b71903bb0f53b90b28d607b8e20f65cf0a85e30e85d003557a01f5de0de5ea08158602d5dc0429810f899512298208a7d40ec99011099c0cc7e00a598e09e46d13410400b10b0007fa0345a009d74e16c7e609c7d207258c0b457808305a0043b50bc3c100f05d002008048c1b00c1bb0032be02b10702405f04773a1d773506772906d7261c8000bc450d20705802101326302f26106a26504125f07725d06178a03077e03326905d0ae00a0b50387a40a12670bf5b901696b0c07bc0a391413b40b0540b10b19380e35c502c5d00355f603758602d5dc04297710598208a9a803e7e00a598e09e7c80519200e50005a157756f56956756350d4172bf1050090750a17a50382670920b405d26802241502040b0540b10959380e35cf0a85d00355de0de5ea0815f603758602d5dc0429810f898208a99011099c0cc9a803e7e00a598e09e10400b10b0007fa0345a009d74e0e192a0f07d207257808305a00405d0022be02b10702405f04741601ec1b00c1bb0037261dd000bc420d05800905020978c20a5330a253e0f25300e752414526601326302f26106a26504125f07725d0617980f178a03077e0330ae00a0b50760005eb5df5dd5d12681ba0b000902201326302f26106a26504125f07725d06178a03077e03326709f0ae00a5d00355dc0420b507698208a98e09e2690d70004151050b002001326504d26303c7970360b000a0af02026709f41401e25d23626123525f19d26905d5e906440b0c599b12746d13410400b10b0007fa0347ec03d5a009d5920ad05a00405d00274e0e17400d4c1b00c2be02b10702405f0470b505c000bc441620d05801e00a0b10f40af03b9440ce92d0af41201441108f5c904e97b10740f0177cc08425d23626123525f19d5720cb26905d5e90645d003558602d5dc04240b0c599b12798208a7e00a598e09e46d13410400b10b0007fa0347ec03d5a009d5920ad05a00405d002c1b00c0b505c2be02b10702405f04774e0e17400d4000bc441641420d05801e07526201326711c26512900040f26826025e25c01700a0b10b50af03b93e0f792d0af41201440f01e41502226905d41108f40b0c50b505c4170905e30e89951227e609c58c2338e82345363ad52e2c05110f96e53ac6dd3ab6be0b65c904e97b1077cc0845721d98ce1da51c1d36cb08b1b20081b93aa1b12d25bd0176ed2d196f0111b71971b516e6d313853e1175241483be0193bb2d77c00a78be0885620505660bd3bd0823b90d38d607b8f006f5d003557a01f59405b5dc04298208a7d40ec7ee07898e09e46d13410400b10b0127e006058608605a0043b70ca3c100f05d0023b50bcc1b00c1bb0032be02b10702405f04700804874305973408972904f711052000bc450d20905801122f9190bb05a004211,
0x13bb20e20805803800520b05a2070677340f658602d7e00a510400b10b0007fa0345a009d05a00474e08c20d21f21110021300105d00250d011c1b00c1070242be02bbc502205f0478e30b20003b920e2080580370193bb0f53b90b23bd0823b71908e20f68d607b73506772906d20600520b0c820d0cb56b0d55730847c515f7cd1e30b000a0af0752691370b50384130af5f603792c21b4110a940f0a640b0549380e39a803e7a40a15d003557a01f58602d5dc04298208a7d40ec7e00a598e09e10400b10b0007fa0345a007e8fc24c54a06941602220905020f0213bf1de05a0043b50bc3c100f21300105d002c1b00e1070242be02b05f04726702721107f006046000bc50580220750ae00a26905d0b10b10b50385c502c5d00355f60375dc04297710598208a9a803e98e09e10400b40b05410b0127a40a19380e37e00609200e57c80515a007e58608656e0628fc24c05a0043c100f05d002c1b03154a0691070242be02b41602205f04726702700604673408971c094000bc52090580500d33b80198f006f3b70ca7430592080053bd06e3bb0ae20d0d48ef0667410ad59303d7ed12799a0645e80f49440ce20b14b2071d773b0b458d09c7e71229940e85e20b593e0f74120220b000a0af07526905d5d003559405b5dc04240b0c598208a7ee07898e09e46d13410400b10b0007fa0345a007e8fc24c05a0043b50bc3c100f21300105d00220f02154a069c1b00e2670273bf1de21107f0060461070242be02b05f0470b505c000bc541605802202220905020d06c0b000a0af07526905d5d00355dc04240b0c598208a98e09e46d13410400b10b0007fa0345a007e8fc24c05a0043c100f05d002c1b00e54a0690b505c2be02b10702405f047267027006046000bc541641205802207725e01326504126302f26106a25d09b77e03378a0300005dd5d12682660af07500a0af0550b10959390a992a1df41001440f01725d23626123525f19d26905d5cf0a85dc04240b0c59810f898e09e46d13410400b10b0007fa0347d20725a007e5780838fc24c05a0043c100f05d002c1b00e54a0690b505c2be02b10702405f0474151230060467261dd000bc541641220d05806c01440f19e4111df9210b192b0955c502c5cf0a840b0c59771059810f846d13410400b10b0127c80517e00607d207256e06258608657808305a00405d002c1b00e2be02b10702405f04741512373408972618f71c094000bc54164122090b105805000520b09920706d74206f72807b8f10ee8d71903b60193bd0503bb0f53b90b28e20f673502257a01f59405b58602d7d40ec7ee0787e00a510400b10b0007fa0345a007e8fc24c05a0043b50bc3c100f21300105d00220f02154a069c1b00e3bf1de21107f0060462be02b10702405f047000bc541620c2080b105802202c5c40739771057720937c805126001356e06225f19f25d19971c19a20a00526504d26303c20706d79703672807b26905d5e906457a01f40b0c599b1277d40ec46d13410400b10b0007fa0347ec03d5a007e5920668fc24c05a0043c100f21300105d002c1b00e20f02154a0690b505c2be02b10702405f0472670273bf1de21107f0060468ee06e8d7082000bc54163bd20c2080b1058050005211100213001c1b00e2be02b05f04720b05a20706700073520e20c2080580221cf3ba0193b91ce3bd0828d607b57a01f7d40ec10400b10b0127e006058608673418b05a0043b711f3b50bc3c100f05d002c1b00e2be02b10702405f0477290650003be20f0580210144152e14130ce92b0959450f40b002241108f5c904e97b10740f01726123925d23825f23726905d40b0c50b505c4170755762e07cc0845721d956e2dd5683b85662da5cf0a89810f87d20725782c38d22df8ce1da8ca2dc8c43b78c22d98d422a5222635202de51c1d35182db5123b65101396d12d46cf3b56cb2bf6c726a6c13b46bf17e1b80081b33b31b11f16d926052a3b28dc3b11b71971b516e56210c5803b06d31388be10d7da06c5a009d74e13672f3af5241483be0193bd0828d607b5e90645d003557a01f5de0de5ea0815dc04299b12798208a7d40ec99011099c0cc98e09e46d13410400b10b0127ec03d7e00605920ad5860863b7,
0x140b11579604d7900870003bf2650b10580110a99380f378b02f26201326711b4100144130f793f0b525d19940b0c540f19e2650877910635e30e89951227e609c58c0b42691fc4170e59210b146d13441502373a14b26109325f1217730735c502c9771057c805156e06271c19a58602d5dc0427e00a598e09e10400b10b0067bd02556308820a0348bf0d620d01e7110fd50d011bc50220b002a3be02005a00421300105d002c1b00e05f0471070242be02b00020805801e01e4170f092b0955cf0a89810f810400b10b0067d20727bd02557808356308805a0048bf0d605d0023be02050d011c1b00c20908905f0471070242be02bbc50227350b07261dd71104500020d0b105801e01441509f41111b2660132650874130f779106393f0b55e30e89951227e609c58c0b473a22b40f01726322326123925f23725d23826905d20e00520703740b0c541703446d13410400b10b0067bd02556308805a0048bf0d67110fd21300105d00221110050d011c1b00c0b002a05f0471070242be02bbc50220b50213be02000020c20a20805803409f41401426601340f01726508726114a4130f779106393f0b55e30e89951227e609c58c0b473a1d74170f04111df40b2e52692e426318625f14c25d13e92b09577d09a5cf0a89810f87d20725780837261c810400b10b0067bd02556308805a0048bf0d605d0023be02050d011c1b00c20908905f0471070242be02bbc50220b50217350677110440002070b10580370a85ce0959810f892a0f07d20725780837261c820600520f0ef7410ad59303410400b10b0067bd0255630888bf0d67110fd05a0040b002a21110050d01121300105d0023be02005f0471070242be02bbc5022c1b03100041720c20a2080580340202090893bf0d67350868be0885870605620257e10127bc00610a00b10512799a0645e80f47110fd05a0047ec03d50d01121300105d00205f0471070242be02bbc5022c1b0319440700005934170b105803406499b1275e80577ec03d9440705920668ee1d679608553c0df53e0f25300e75241457980f141601441509f41311a26607526905d4110a940f0a640b05477e03393805578a0305d00355ea0815dc04298208a99c0cc98e09e10400b10b0067bd02556308805a0048bf0d67110fd21300105d00250d011c1b00c0ae00a05f0471070242be02bbc50220b50210003bf0b005802a0ae8ef0663ba0195930003bd0823b90d30b10738d607b8f006f5c502c57a01f59405b9771057d40ec7ee07810400b10b0127e00607721fc7c805158608656e0623b70ca74305973408972904f71c0942080203bf0d68be08856219c76606b5b901696b05e05a0047110fd3c100f21300105d00250d0113b50bcc1b0311070242be02bbc502205f04726807641605c0000b50580210ee8f006f74309920a00520706d72807b8d719057a01f59405b7d40ec7ee07810400b10b0067bd0255630888bf2d620d2e33b60193b90373bb0383bd02020f02105a0047110fd2111003b50bc3c100f21300105d00250d011c1b00c1070242be02bbc502205f0470003be20805802011b4100142660134130f740f19e26109393f0b59210b17730735e30e85c502c9951229771057e609c7c805141502358c0b456e06225d19925f19f73a14b71c19a26905d20a00540b0c520d01e4170700b52e226504d26303c20706d9450f479703672807b5e906457a01f58602d99b1277d40ec7e00a546d13410400b10b0067bd0255630888bf2d87ec03d0b000059206605a0047110fd21110021300105d00250d011c1b00c20f0211070242be02bbc502205f0478ee06e8d70820003be3bd2080580200df53d0855241455300e753e0f279705777e03378a0307980f19440700ae00a4160140b509240b0e940f11c41111b41311a2660e24150205e90645d00355ea0815dc04299b12798208a99c0cc98e09e10400b10b0007fa0345a009d74e08c46b0c92bd02a05a00421110005d0027ec03d50d011c1b00c1070242be02bbc502205f0470005933be0b005800000520b05a2070677340f658602d7e00a510400b10b0007fa0345a009d05a00474e08c20d18521110021300105d00250d011c1b00c1070242be02bbc502205f0478e30f5000,
0x10b101e2641067bd05f10600b36900d1bb00300700910b12dbc50152111003b50bc2bc01a05f07c2bf0160b50762690043c100f213001c1b0310580000004171040161dc05e10021000520d0b020b05a73407158610820f06520904f20706d72803957a01f7d40170ae00a0b101e1060160b5076269004213001c1b00e0580000004172bf1040161282650877910635e30e89950560002681070b101e03b0ae00a0b112826504177e0ff92d05857b1600b50762690045d0035c1b0319820100007d44172bf10701700520f05320d04520b04a20905220704471004c21110056202521300105f0c67bc006c1b03110a00b0580000004172bf10610401600520f05320d04520b04a20905220704471004c5620257bc00610a00b1070172be01621110005f0d8105004213001058000000c1a2690041370b52e27973b940b12c40f12641112e4131305e906459303d99b02e7ed0d10002bf26910701706b76719c5b901656304c7110fd96b0cd50d0407bd05f10600b0b413710b12d40b12c40f12641112e4131302bc01a0580000002be26921210401610346b12596a0165b806b1070d176719c7ec03256304c53c0df7110fd50d0480090a21bb00352402653206853e029530028bc50152bc01a0b413710b0122bf01121300140b12c40f12641112e4131307d40ec7e207d7ee0787e00a5058000000c1a2691050040924150d70b413726800240b0e940f11c41111b41311a00041726700200520f06520904f20d0b020b05a20706772803973407157a05858607a92c03b9380550ae00a0b10367960855e906499b1277ec03253c0df50d0480090a253002853e0295320685240262111002bc01a05f07c5d00355dc0422bf01198208a7d40ec7e207d7ee0787e00a598e09e10400456f0e59210021070c11bb003213001bc5027c1b0310b507605800000041726826700200521110020f06520905920d0b020b05a20706705f1dc7280397420ac73407157a01f59405b58602d2130017d40ec7ee0787e00a5058000000c1a2bf10501100520f05320d04520b04a20905220704471004c21110021300156202505f0c6c1b00e2be01a2bd12d7bc00610a00b05800000056e10610400400520f05320d04520b04a20905220704471004c21110056202505f0c62be01a2bd12d7bc00610a00b10500256e2852130011070c1c1b03105800000092141726826700200520d23a20b22621110020f06520904f20706d7361e005f1dc72803958819857a01f2be002213001c1b0317d40ec7e207d05800000056f41726826710500200520f06520904f20d0b020b05a20706772803973407157a05858607a92c03b9380550ae00a0b10365e906499b1277ec03279608553c0df50d0480090a25d00355dc0421bb00321300153002853e0295320685240262111000b507698208a7d40ec7e207d7ee0787e00a598e09ebc5027c1b0312bc01a05f07c05800000056f4172be2682671050020d38f006f3b80193bb0ae59405b7ee07810400b10b0127e00605860863bd06e8ef06605a00459300005d0023b70ca7340893bf02a3b50bc05f0471070243c100fc1b00e2be02b74305920801e0b10110000580000113be0193bb0ae8ef06659303d7ed12799a0645e803679604d26401326702040f0174170f04111df40b2e53bd0822610937730735c502c9771057c80512692e426318692b0958d607b56e06225f14c25d13e77d09a5cf0a89810f87d207257808372618f71c0940b50213b90d38f006f57a01f59405b7d40ec7ee07810400b10b0127e006058608605a0043b70ca3c100f05d0023b50bcc1b00e74305973408972904f05f0471070242be02b20801e0000b105801109f41401441311a00041641040e40a2670b40201476ec0aa1b40496d20910020070052495372348e92331b708d1b910400901850d0115232e153d1d658d09c53e11736900d1bb003007009bc51234140144170f052414892b0958ef0668d607b8f006f5cf0a859303d57a01f59405b9810f87ed1277e71227d40ec7ee07810400b10b0127e00607d207258608657808305a00405d00299a0649940e8c1b00e74305973408972904f72618f41312b5e80365e206305f0471070242be02b20801e0b502141112a40f129,
0x179604d79008778e18a7881db26401340f0a640b05426302f26106a25d09b41108f93805578a0305dc0425e10e65e90645db0db0ae00a5c904e5e30e898e09799311d99b02e98d0740b101e97b01c2670a099505610600b10b0067bd02556304c36900d1bb00300700925f19d7110451050082690043c100fc1b00e2be01a2bd00c0b505c417002058000000bc47e020d05e00f03972906d57a01f7d40109830355d10755dc0420ae00a98e0970b101e2670a010600b10b0067bd02556304c711044105008269004c1b00e2be01a2bd00c0b505c4170020580000007e020701506572803957a01f7d40109830355d10755dc0420ae00a98e0970b101e2670a010600b10b0067bd02556304c711053105008269004c1b00e2be01a2bd00c0b505c4170020580000007e020f0123be40a01440f3bd4113bc4153bb41312b26401326322326123925f23725d2383be0193b711f3bd06e8ef18e7400ef3bb0f53b90b220e00520d0b020b05a20706759303d0ae00a7ed0d10b101e2670a010600b10b0123b50bc8e218d7340717e00602111001050082690043c100f213001c1b00e2be01a2bd00c0b505c41700205800000058720805e0110287e009798f0425dd0559391d55310cf1b40496d20915240267d40109830355d10330020070052495371d453523b41401441112a40f12940b11577f0411b708d1b910400901850d04053d03252307993f19b93d18941312b79008778e18a2641067bd05f5e10e60ae00a5e30e87ed0d199311d7d304b0b101e99505610600b105008269004c1b00c36900d1bb003007009bc501510b12d0b505c4170020002bd00c05920800520f06572803957a1ac2070677340715861b220d23a7361e05883ba20b0997420ac5942a021110005f07c46c1c098208a99011099c0cc98e09e2bf011269004213001417002058000000c1a10500804f20800520f06572803957a05820d0b020b05a20706773407158607a92c0ff9380f377f06178b09b25c01326303c26109326504d7970367730735e906499b1275c502c7ec03253c0df97710550d0480090a253206853e0297c80b30b000a0b50765240267d40ec7e207d7ee0785300287e00a55180081bb003bc50152111002bc01a05f07c0af0752bf011269004213001c1b0312670025d00355dc04298208a98e09e10401625f0171b702005800000041700214a26001325d13e79106377d09a5e30e89951225cf0a87e60809810f85361628921ad7d207952216336601d3650c43630fa3610d90040070030986df1676d016426504d26303c7970365e906499b1277ec03235f0ba53c08d50d0481b91040090a20b000a36900d1bb0030070090af075bc50155d003552402653206853e0295300285dc0422bc01a0b507698208a7d40ec7e207d7ee0787e00a598e09e2bf01126900426700210401625f017c1b0310004171b702000520d0b020b05a20f06520904f20706d73407172803958607a57a0589380f392c0ff78b09b77f06125c01326114a7910635e30e89951227e608053622d6e422e1b00081b50e01b31206c71240040070030b926504d26303c7970365e906499b1277ec03253c0df50d0481b91040090a20b000a36900d1bb0030070090af075bc50152111005d003552402653206853e0295300285dc0422bc01a05f07c0b507698208a7d40ec7e207d7ee0787e00a598e09e2bf01126900421300126700210401625f017c1b0310580000005184171b60081f31b00081b71646d11635230797d30f89800a85ce09a77c14c1b50e01b31206c71245190b37c910597602c5c40737721210040071b91040030b90090a20b000a36900d1bb0030070090af075bc50155d003552402653206853e0295300285dc0422bc01a0b507698208a7d40ec7e207d7ee0787e00a598e09e2bf011269004104016267002c1b03100041725f01706e3bc0198ef18e3b711f7400ef20e0052091703bf18c3bb0f53b90b220d0b020b05a2070678e218d73407158607a9380555dc04298e0977e10285310986df0a45930701b40496d20910020070052495370807e70d05240267d40109830351b91041b708d5d103394505700901853d0325e90645230790ae00a79604d77f04150d0407ed0d199b02e7d304b,
0x100b10b0061070027bd02505f04356304c711001105008c1b00e2be01a2bd00c05800000000000520f05320d04520b04a20704421107fbc4003209007213001c1b00e2be01a2bd00c00071100119d20c00520b19f25e01326512b41201440f0a640b05426302f26106a25d09b41108f93805578a0305dc04220701598e09720f1027e102d58311e0ae00a5c904e5870117dd10e0b101e97b01c5303c541512326702721107f006046bc4003209007269004213001c1b00e2be01a2bd00c0b505c41700200010705e00203f0ae00a0b101e10600b10b0067bd02505f04356304c711052105008269004c1b00e2be01a2bd00c0b505c4170020580000002090073c425c01325f3c32613c22633c12653c021000520f05320d04520b04a2070447100435631312670a010600b10b0c605e003105008269004213001c1b00e2be01a2bd00c0b505c417002000bc420800311336001d1b122e3631f23671463651656e522d89316289913200400700301035f0ba1b708d50d0481b50cf1b910400901b53e1415322e79460ed93a2e65ea0815de0de99c03a99011153d1d25371d453523b52f2257ef05b7e319894505793f19b93d1899371435e10e65e90645db0db5e30e85950ac5891e05301d579604d79008778e18a7881db99311d99b02e98d07499505674309973722641401441312b26401340f0a640b05426302f26106a25d09b41108f93805578a0305dc0420ae00a5c904e98e0970b101e97b01c2670a010600b10b0067bd02556304c25f19f71104a20a00520f01236900d1bb00300700920d00f2111002070157e102d587011105008269004213001c1b00e2be01a2bd00c0b505c417002058000000bc420805e0030fe1b11163651093631b400901835f0babc526d6de09888c16d89a27550d0ea00053f5311ba1b81b61b400301009100200700524952414852322a8d62123be01957a01f3bd06e7d40108ef18e8d53bf98303559303d5790726d30495d10757ed0d17d304b3bb1853b921f3b72e33b52817400d41b708d1b50cf1b910400901b5322e793a2e65de0de9901117e31985891e073723a7261dd5301d553d1d25371d453523b52f22541401494505793f19b93d18993714341312b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4274843648 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4274843648) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4274843648 12 c_Sw_m5s4_4274843648 (by decide +kernel)

theorem lb_m5s4_4274843648 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4274843648 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4274843648 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4274843648

def f_2 (x : Fin 5 → Bool) : Bool := (2827526144 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_2827526144

def f_3 (x : Fin 5 → Bool) : Bool := (2861080576 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_2861080576

def f_1 (x : Fin 6 → Bool) : Bool := (14756256113368236032 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (25 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4274843648 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4274843648

def f_4 (x : Fin 6 → Bool) : Bool := (18444757191756873728 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true ⟨(fun k : Fin 5 => (25 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (336279037667867111566951999800894029824 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨1, by omega⟩ false x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_4 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨1, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨1, by omega⟩ ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (26 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [9, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100014__k8

theorem PEqualNP.Outside.V_meta_100014__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279037667867111566951999800894029824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279037667867111566951999800894029824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100014__k8.upper, PEqualNP.Outside.V_meta_100014__k8.lower_0⟩
