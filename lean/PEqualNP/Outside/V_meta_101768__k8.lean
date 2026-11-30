import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101768__k8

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

def f_m5s3_4210083840 (x : Fin 5 → Bool) : Bool := (4210083840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4210083840 : List ℕ := [0x1000000000000000000000000000000000000005d00000ba80000009a00000000052c0000000000000000000000b70000000005280000000000000545240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026400000000000000000000000000000000000000000000000000000000000000093005180000000000000000000000000000000000000000000000000000000000000000000000000000000028a0000508000000000000000000000032000c60000000011d000000000000000000000000000000000000000000000000000000004e000000000000000000000000000000000000001430000000000000000000000000000000124914835dac0000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f000000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000022400002500036000d4000000000000000000000000000000000000000000000000000002d200000000000000000000000000000000000000000000000000000000000000000003180000000006800000008c0000000000000000000000000000000000000088800005919800640000000000025800000000000000000001d400000000000000000000af00000400000000000000000000000000000000000004d8000000000000000000000000000000000000000000b980000001f8000000000019200000000000000000000000000000000f80000000010c000000000001e800010d369e834190c05c2c008a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055eac00000000000000000000000000000000000000000000000000000000000000000000000000000011ec147261080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d6000000000e800001c000000000000000000000bc00138502a9dcec00000000120001fa9e000000000820000144000000000000000000000000000000000000000000000008f0029c0000000000000000000000000000000000000000000000000001a4000000000000000000000000000000000000000036512ba2f1d0e600bbdd95e00000000000000000000000000000000000000000000000000000000000000000000000000000000127000000000000000000000000000000000000000000000000000000000000000004980000000000000000000000000000000000000000b680000000000000000000000000000000000000000000058162003480000000000000006aa053d1b8d00000d40049400000000000000000000000000000000000000000000000009cc9000000000000000000000000000000000000001239f000000000000000073000000057000004a1609456b92284c0a1009010181b,
0x10000000000000000000000000000000000000000000000000000000000186000037d791400378cc0000000000000000000000000000000000000000000000000598000000000000000001420000000000000000000000000000000000016a000000000000000000001ad4f55000000000000000000000000024ac001b1135d800a46500000000034255a20000000000000000d56100000000000002b6000000000000000000000000000000000000000047c0000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000005c000000000000487c520000000002186f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4000000300000000000000000000000000000000000000000000000000000002d80000000000000000000000000000000000000000000000000000000000000014400000000000000a74000000000000000000000000001d7651e6c0059000f2d30000000000026a38000000000000000000000000000000000000000000000000000000000000000000000000009bb10000000000000000000000000000000000000000000000000000000000095504000000000000000000000000001ce00000015a000000000b07b9e00000001880000004c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a230000000103003fc0000000000000000000000000000000000000000000000000b380000000000000000000140000000210000000000000000000000000000000000000c700000000000001fa00238000000000020200000000000000000000000000000a805400008380200000000098000000000000000000002d000000000408000000002b8000000000000000000000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000006500000000000000fe7e0000000000000000000000000b88000000000000000000009c850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009980000cf5eb38000000000000000000000000000000000000000000002ca0000000000000001460000000000000000000000000000066001d600000026a00b9000015a41800000000000000000000000065a91008d3fafd7c006680000e4005300000000000162000000000000000159000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c6e255d5000000000000000000000000000000000000000000000000000000000000038d55530000000000000000000000000000000000000000000000000000000000000aca900000000000000000000000000000000000000000000000000000000000009080000000000000000000000000000000000000000000000000000000000008812400000000000000000000000045e311930944000000000000084800000000000000000000130a85add6cb55a000000000000000000000000000000000000000000000000000000000000000180ea8a2fa3116c24b9f4f89672aa54cdc70a95b74d6d3740000000000000178885c2d10cf0013b9d000000094ca27f05824180c42003d0a8b8018080000799101e0b00001ec11050200000598040056000000000000000000000000000000000000000000000000000000000000000000024400000000038000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000164000000000388000000000000000000003c0000000001c00000000000000000000001e40e00001e2001180000000013c0000000005200003c000000000000004c8000000000000000000005000003bcb80000000003700001dc2700001da077d3e5f600000000000000025857000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ac000000000003c000000000000000000000000000000000000000000000000000000000000000000021e000000000000007c400000000000000000000000000000000000000000000000000000016800000000000000e400000000000000000000000000000000000000000000088130000000001c13a5b00000000000000000000000010e00000d8000000086310000000004f9ecce000000000000017400e900000000000000003bae80000000000000000000000000000000000057d8a0000000000000000000000000000000000002a0000000000000000879ecb80000000000000000e8000000000000000000736f0000000147a8009a6e000000116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4210083840 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4210083840

def c_Sw_m5s3_4210083840 : List ℕ := [0x103161201f6060256000304c200c4b601d4b000d2090027f00009db0ec0004082060ab0c313b2a80122a513a2a31392ab0632a70626a807800201a0050992ad0100070075560d30009324094061590080c20122a90212a302015a0b81571382a513754f0c369f1362ab0632a70626a813500401a2ad01015d0090070070030d21590800009325584094063fe00808e08e1ae00f1ab08d5bf0c21ad04f5ad0231b300e98705300046f45d1b01a81a605d08d00f1af09b1a907d1a70d15ac0645ab0d059d0cf1ab0f01ad0f105600b05d0b72f71346ec1331b10b62fd0ce2f90cd70e1320590672ff07f2fb07e6fa0cc7020cb6fc0ca3000f22aa0122a71316c413048412f42412e44d0c974112d2a90926ba12c77812b61c12a5f00c83f81294530c745b04b43005746e02f41a0934620c640e0c545c0147470c474f06662805676201e61201f7560876060257500420aa0030b10135eb0793f30776930ed0ad07a5f609a5fe04a3fe0c340609900401a0030ef2a51282a312757512656b12555612454e1235481222ad01000700700901c9330055430243560b31b300e05b00a9870534d80554cc1214c200c4b601d4b000d4af0224a70984a105b49b0060af0017f00009db0ec0005594092051550b60442fd0892ff0742fb05e2f908b2f708a1b00f230304398705300093246f46345d45a4523002ab1550050f200b05706505d0230590945bf0975ac0765aa07d1a80f21a712005b00a98705300093246f46345d45a4523002ab1b01550050f200f1af08e1ab08d1ad04f5bf0c25ad02305c0f21b300e98705300046f46345d45a4523001b01a81a60f20442ff0c12fd0962fb07c2f907b2f70951ae00f1ad0f11ab0f03030431b300e98705300046f45d45a4523001b01a81a605c0f211f5ab09405800b0570655bf0c005b00a98705300046f45a1ad05c0f111e5a211d05800b0570645ad05405b00a98705300045d4521ab05c0f011c6a711b40704a5ff07a0ac0030ab01f61309341b0bf0b10136bb0925eb0792a80123f30612ab0632a70626930ed6a80784c200c4af02249b0060af0017f00009db0ec00056a5574092ac2a42a22050030ef01a0050770030610006925423f30080060ee0122ab0912a90902a708f0006932ac2a42a20ed11a15401115311900055815c15a1581560b81181aa00f1ad1171af1161a70501a90601b300e9870530002fe2fc2fa2f82f61b005d0b71155d411405c05f9870530004854313011b10b604430105f2ff0741b000f1af08e1ab08d5bf1132fd08c2f90be2f70bd6fd1122fb0bc70f0bb46f1111ad04f1a90761a70755ad0ba45d11005800b0570b405d10f61310e60110d44610c0b00083560b33030431b300e05b00a9870534c200c4b000d7f00009db0ec0005eb2070b504430105f2ff0742fb05e2f908b2f708a2fd0891b000f1af0881ad0b91ab05d1a90731a707259610b3030431b300e98705300044705c0570b40b834d0b434f0b53510b635310a35510934b0b32061089870533590b79db0ec0003560b30042030192010181ff0171fd0161fb0155ea0130b00030ad07175a1070ab0427511063520b83551053510f034f0ef34d0ee34b0ed3571042071032050059320534bb0704b000d49b0063590b72090020af0017f00009db0ec0009870530042030192010181ff0171fd0161fb0155ea0130b00030ab01e7631020ad05c74c1012050059320532070b64c200c4ad04e49b0062090020af0017f00009db0ec0009873510f00042030192010181ff0171fd0161fb0155ea0130b00030ad06f7541000ab0427510ff2050059320532070b54b501b4b000d49b0062090020af0017f00009db0ec00098734f0ef0042030192010181ff0171fd0161fb0155ea0130b00030ab01e7630fe0ad0867400fd2050059320532070b44c200c4a105b49b0062090020af0017f00009db0ec00098734d0ee0042030192010181ff0171fd0161fb0155ea0130b00030ab0877570fc0ad0867400fb2050059320532070b34b601d4a105b49b0062090020af0017f00009db0ec00098734b0ed0fa7ef0f97ed0f84460f73f20f605a0f57f100649a0f40060b29320539860f30ae0f27f30f17eb0f07e90ef7e70ee7e50ed7e30ec0009db0ec,
0x15420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ad09e0ab01e74e04b76302f45a06746f0de05800b05705b5ab14e5a314d59c0d173b08444708a5bf0835970721a600f1a914c1af07b1ad0a51ab0a405d07670f0cd6fa14b6ec14a6e91496e71483560b31b300e05b00a9870534c200c4af02249b0062090020af0017f00009db0ec0002f91b005b0122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ad0867400c944c0cf0ab01e76302f46f0dd3560b34c200c4a105b49b0062090020af0017f00009db0ec00073a70e6ed6e85aa5a259d05705b14705800b0570b405b00a9870530006e659644705c08a0122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ab04275101445d0760ad04c73a04d4460475970731a800f1a70502f70891af07b1ad0a51ab0a43560b31b300e9870534b000d49b0062090020af0017f00009db0ec0002f91b005d0760122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ab04275101445d02305c0dc0ad04c73a04d4460895ac0751a600f1af0951ad0db1ab0da1a90d93560b31b300e9870534b000d49b0062090020af0017f00009db0ec0002f71b00890761a800f1a70505ad0231af07b1ad0a51ab0a41b300e98705300045d2f92f61b005d07604705c0dc5970721a600f1af0951ad0db1ab0da1a90d91b300e9870530004462f71b00890892fc0442ff0742f908b2f708a2fb05e3030439870530003001b107400f1b10d81af0881ab05d1ad04f1a90761a70755960475ad02305c00b05705145c01475006b60105820400420304020103f1ff03e1fd03d1fb03c44704d61b03b5fb03a5f30295ef0395ed03873b04c0ac0030ab0c32070080b10135eb0783f30610590796930636fd0a32ad0104090629330413560b31b300e05b00a9870534cb0374b000d4ab0284a302749f03649d02649b0062090020af0017f00009db0ec00040e3010030610945aa07d1a800f1b105f05d0231af09b1ab0545ac0d745c01430004475006b2ff0a22fb0821ad0811a70a16010587070a070106a5a906920400446709f20304046104645b04b45905920103f1ff03e1fd03d1fb03c75b07161b03b75506f74f09e74d05c5fb03a5f30295ef0395ed0380ac0030ab0c32070080b10135eb0783f30616930632ad0109330b20071462f90be2f70bd4090622fd08c3560b33030431b300e9870534cb0374bb0704b501b4b000d4af0224ad04e4ab0284a302749f03649d02649b0062090020af0017f00009db0ec0006fc0590030790792040042070b52030192010181ff0171fd0161fb0152090029db0ec0005eb3f20780912aa0122a90902a708f2a50d62a30d50006932ac0630122ab0912a90902a708f2a50d62a30d56920612ad0103f20799330052040042070b52030192010181ff0171fd0161fb0155ea0130b006249b0062090027f00009db0ec0004090030620922a80122a51452a31446ba0bf6ae14341a09340e0c52ab0632a70622ad0109330052040042010351fd0341fb0332030321ff03161201f6060256000300aa0030ad0c86a80782070083560b34c200c4b601d4b000d2090020af0017f00009db0ec0004090b00030621422a40122a91416991406ad13f2a313e54813d3f90c855c0681520111590c21550b600901c15b0d415709d5580d25f113c2ad01015d00940704a93300540d0452040042ab0632a706220304020103f1ff03e1fd03d1fb03c6a807861b03b60509c5ff07a5fb03a5f30295ef0395ed0384cb0374b501b4af0224ab0284a30274a105b49f03649d0262090027f00009db0ec0004092060ad0030c80042010351fd0341fb0332050582030321ff,
0x170f0ce7001596f615815d0090070079330051ad0e420400405d01500306246e02f2010351fd0341fb03345c0142030321ff0311af0966fa0e31b10744080c376201e61201f6060257500426000302070080b10133560b31b300e05b00a9870534c200c4b601d4b501b4b000d4af0224ab0284a70982090027f00009db0ec0003002fd0ab01608e0090af54302b55909d0009324094063fe3f215701707769306300401a00906e5800ae54302b1560164300576280560aa0032ad0100070070ad06d0030629330055ea06c0b10134d805549b0060af0017f00009db0ec0004094023f320515a15801602a54207715201100401a1550b600901c6930635580b82ad01015d0090070070030629330050004093f320515a15815601608d46e02f45c0141a90601a705076201e7500422f905b2f70893560b34c200c4b000d7f00009db0ec0001b00ab05d0150122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee0090483f20786930632ad01015d0090070079330052040042070b52030192010181ff0171fd0161fb0155ea01349b0062090027f00009db0ec0000b101301115702b15502415302a5420ee6930631590e215b0e12ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ab01e76302f46f08d45c1570ad04c73a04d4460475ad05459705d1aa00f1af07c1ad0a81a70501a906005c05e2f905b2f70891b10743560b31b300e9870534c200c49b0062090020af0017f00009db0ec0003002fb05e0ad5450ac15201100401a1550b600901c00306240805860006b75101445d05105600b05906a46104675506f5580b815b0aa1570ab1590a915d0090070073f508593300520400420304020103f1ff03e1fd03d1fb03c61b03b5fb03a5f30295ef0395ed0380ac0032070080b107573b0840ab05e44708a5c91565970731a800f1a70727000826fd07e6e70a71ab0e01b10741af07c1ad0a83560b31b300e05b00a9870534cb0374b501b4b000d4ab0284a302749f03649d0262090020af0017f00009db0ec0003002fb05c05e05255c06800401a15201100901c1550b65580b81570ab15b0aa1590a93010ca15d00900700793300540d0452040044080c32070080b107573b08444708a5970731a800f1b105e1a715560505a75404646006a00307905800b0570512010351fd0341fb03345c0142030321ff0311ab0e01af07c1ad0a87000826fd07e6e70a761201f6060257500426000303560b31b300e05b00a9870534c200c4b601d4b501b4b000d2090027f00009db0ec0005c82fb0ab05c05e0122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea01349b0062090027f00009db0ec00073a0b10750122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea0130b00030ad06f7540464601540ab01e76302f46f06505600b0590755b00df73b08444708a5970727000826e70a75bf0833560b305b00a9870534c200c4b501b49b0062090020af0017f00009db0ec0003002fb1a705c07205255c06800401a15201100901c1550b65580b815b15315915215715115d00900700740d0459330052040042010351fd0341fb0332030321ff03160505a4080c361201f6060256000300aa0032070080b107676215075014f46e0bb45c0ba70e0bc5ac0750ad05c75404674c0590030794600a64580691b105e6fd07e5b00df5a80a13560b39870534c200c4b601d4b501b4b000d4ad04e2090020af0017f00009db0ec00073a3002fb1a70590750122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a5420ee6930632ad01015d0090070079330050090482040043f20782070b52030192010181ff0171fd0161fb0155ea01349b0062090027f00009db0ec00076375173a0b10760122ab02e2a90212a702d2a502c2a302015a01115904915702b15502415302a,
0x10180b10133560b31b300e98705349b0060af0017f00009db0ec00030000516c56516b15201100401a1550b600901c5580b815b0aa1590a91570ab1a800f1a716a5b21694620c641516815d00900700793300575608760d1672040042010351fd0341fb0332030321ff0314080c361201f6060256000300aa0030ad07175c16675a09f4681654660a01af0c17081647060a200307905800b0570516fd07f7030ea2fe0442fd0162fb05e1ad0422f70892f905b1ab0191b107445c0147500182070080b10133560b33030431b300e05b00a9870534c200c4bd1634bb0704b601d4b000d2090020af0017f00009db0ec00030005c00501c0080c255808015802b15b16240704a5ff06615d00900700774e04b40d0454050e993300545a0f120400446e02f2010351fd0341fb0332030321ff03160505a5fd0e84080c376201e61201f6060256000300aa0030ad07175404674c05975a09f4600a64580690030794660a005800b0570517060a26fd07f2fe0442f905b2f70892fd0162fb05e1b10745b00e75a808145c0147500182070080b10133560b330304305b00a9870534c200c4bb0704b601d4b501b4b000d4af0224ad04e2090020af0017f00009db0ec0003001ad05c0420ae1560b858106e55901c00801a00502b4300572040042010351fd0341fb0332030321ff03162805661201f6060256000300aa0030ad0172070080b10133560b34d80554c200c4b601d4b000d2090020af0017f00009db0ec00040c40940640415c15a15800600202b0681520111550b62040042010351fd0341fb0332030321ff03161201f6060256000300aa0030ad0174080b15580b81570b055d0522070080b10133560b34c200c4b601d4b000d2090020af0017f00009db0ec00040c40640415c15a15800502b04c73a04d0ac0034460470ab01505c00b0590d759705d6fd07f2fe0442f905b2f70890570642fd0162fb05e1b10745ad05445c0147500180b10133560b330304305b00a98705349b0060af0017f00009db0ec0003001ab01905860006b20400420304020103f1ff03e1fd03d1fb03c40901761b03b5fb03a5f30295ef0395ed0380ac0030ab0422070080b10133560b34cb0374b000d4ab0284a302749f03649d0262090020af0017f00009db0ec00075001800b05706405d0475ad05459705d1aa00f1a70191a902b05906745b04b74f09e1ad0181af09645c01475006b60105820400420304045905920103f1ff03e1fd03d1fb03c44704d40901761b03b74d05c5fb03a5f30295ef0395ed03873b04c0ac0030ab0166fa0e36f81612f905b2f70891b10742070080b10133560b31b300e05b00a9870534cb0374b000d4af0224ad04e4ab0284a302749f03649d02649b0062090020af0017f00009db0ec0003002fd0160d05aa07d05600b05d06005b00a9870530006fb45a2f81a905802b1605a80a105600b05d05005b00a9870530006f94582f61a70580190e405d0475970b99870530004462fd1ad01802e2aa0120090e62a90212a702d2a502c2a30205450e515a0171590182ad0103f508593300520400420304020103f1ff03e1fd03d1fb03c61b03b5fb03a5f30295ef0395ed0382070080b10133560b34cb0374ab0284a302749f03649d0262090027f00009db0ec0004090ad01715f55d05200401a00700740d04593300520400420304020103f1ff03e1fd03d1fb03c00901c61b03b60509c5fb03a5f30295ef0395ed0380030625580802070080b10133560b34cb0374b501b4ab0284a302749f03649d0262090027f00009db0ec0004091590ad0180ad5450ac15201100401a1550b600901c5580b81570173ff09a40704a5ff07a5f715e15d0090070073f306c3f508593300520400420304020103f1ff03e1fd03d1fb03c61b03b5fb03a5f30295ef0395ed0385eb06d0030622070080b10133560b34cb0374af0224ab0284a70984a302749f03649d02649b0062090027f00009db0ec00040915a1580ad01706855d05215201100401a1550b600901c5580b81570173f30163ff09a5f70c440315d7460c75fb15c1590e24520f015b0e174a15b1aa00f1a90971a70835be0de45615a40d04540704a60505a5ff06675404674e04b46006a45a06705800b0570dd,
0x10475970d844704d3f306c73b04c5eb06d0ac0030ab0c34091775ad02305c05f1b000420400230000545c0147500182070080b10133560b398705349b0060af0017f00009db0ec00000000740d0454050e960505a5fd0e840704a75404674c05915b00d5ff0664600a64580693f500f74e04b05800b45a0f105706546e02f76201e4080c30aa0030ad0045bf0c05b00e705d0235ac04f5a80810030191ac00e20400245c0147500182070080b10133560b305b00a9870534c200c4b501b4af0224ad04e0af0017f00009db0ec0001b00040c200901615802b20400215d00900700793304130000500040c40940640415a00200702e2aa0120090e62a90212a702d2a502c2a30205450e52ad0109330413000050003f415b00d0a36fc05140901705600b05906945905974d05c05d0235ac04f5a808130000545c0147500183560b305b00a9870534ad04e7f00009db0ec0001ad0ad00400420304020103f1ff03e1fd03d1fb03c61b03b5fb03a5f30295ef0395ed0380ac0030ab00d2070080b10133560b34cb0374ab0284a302749f03649d0262090020af0017f00009db0ec0002040020352000041fd0341fb0332030321ff03161201f6060256000302070080b10133560b34c200c4b601d4b000d2090027f00009db0ec0002040ab00d01115900e0002051b01ac00e0560aa0036290570ad01743106e4080eb00802e2aa0122a90212a702d2a502c2a30205801765590d415a0112ad0109330413000050b10134d80550af0017f00009db0ec0002051b01ac15801106705800b05d01505700e6fa0cc45b04b74f0660aa0030ad0174080b15fe04a40609900401a5580805560d30030190090160070079330413000050b10133560b305b00a9870534af0220af0017f00009db0ec0002051b01ac15900e0af3f306c5eb06d0ac0030ab05662905743106e5801755430490b10134d805549b0060af0017f00009db0ec00020515900901601600401a0090110030190070079330413000050002051b01ac15a1580110b81570ae55901c58106e4300574080c36280560aa0030ad01115d0099330413000052070080b10133560b34d80550af0017f00009db0ec00020515a15800901101115502415302a15709d5420af5580eb3f306c4090175eb06d15d00993304130000549b0067f00009db0ec00020515a1580ad0090111746ef1732fa0b72ff0ea3fb17205c00b0590792fd08c7020cb2f70892f905b5f30290ac0030570510ab0c36fd0a340906240e06130000545c0147500182070080b10133560b305b00a9870534a30270af0017f00009db0ec0002051b000301906a70017146104675505a60404540c05255c0b01560191530ad5450ac3f500f05800b05700e05d0154080c30aa0030ad0163000052070080b10133560b305b00a9870534b501b0af0017f00009db0ec0002051b01ac15a1580050160b61540115580b815d00993304130000500040920515a15815615201917044816f73d16e6e816d5ec0853000053560b349d0267f00009db0ec0003f52050ab05900f00f1af09b1ab0541a90971a70835ac0645be06546e02f76201e45c0147500183560b31b300e9870534c200c7f00009db0ec0001b01ac0ab05700e09c60404540c05255c0b01560b85590b140901715d0099330413000054b501b7f00009db0ec00020515a1580ad0050160881ae00f1a70501a906059604744704d73b04c0ac0031ad04f0ab0155ad02305c0051ab0192f70892f905b1b107445c014750]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4210083840 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4210083840) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4210083840 12 c_Sw_m5s3_4210083840 (by decide +kernel)

theorem lb_m5s3_4210083840 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4210083840 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4210083840 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4210083840

def f_m5s3_4293969920 (x : Fin 5 → Bool) : Bool := (4293969920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293969920 : List ℕ := [0x175b3c00000034c0000bf8000000000000000c1338000069000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee000000000000000000000000000000000000000000000000000000000000000000000000000000000ea0000000003c000ee00000000079005f80000005300000be8000000000000000000000000000000000bb27c00000000000007280000004e800000000000014e000000000000000000000000000000025f2e96cb256000000000000000000000000226000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b00000000000000000000000000000000000000000000000000000000000000000000000005401410050000000000000000000000000000000005180000000000000000000124000000000000000000002c8028c00000000000000000000000000000000022a00000640000000027e000000000000000000000000000004c80000000000000008a00000089f0027a0000000000019800000000000000000000500000514000000000000065000000000000000000000000000000000000000000010000000000000000000000a400000000000000000000208000000a20000000000029600000000143a1000000000000000000000000000000000000000000000000010d9c8447a3c1d8e8720000000000000000000000002400000001b60000000000000228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a00000e600000000000000000000000000000000000000000000000000000000000000000000000000000011e00003980000000030a0000001b40000003080000000000000000000000000000000000007258ac0000000000000000000000000000008d6a8000000af0019a002d800000000001ae9700238000000000006300001120000000015700000000000000000000000000000002e00074190000000002de00528012c0000002dc00bc800000000000000000000000000000000000000000000000000000000000000570d268572b4ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026eb7005228e0000000000000001ce00006240000c080000007080176000000000000000000000000000009b0000000000000000000000000b680000005ccd571349980000c8002f00000001d400002d00000c7000000000000000000000000000000a800000000000002a0000000190000000000000000a480000000000000000000000000000255299449e4cac0f8884e1707818260c,
0x10000000008d800007b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000012a0000000000000000018600000000000000000000000000031000000000468000000000000000000000000000000000000005f00000015d00000011900000844d003580000b1181c400000000000000009ecc00000000000000015a000000000000000000000000000005cc000076118000000002e400006008a0000000017100003077a00000000000000000000000000000000000000000000000000000000000000000000002d7c0000000000021800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026400000000000000016a00000000000000000000000000000baa9000000000000000000122000000000000000000ba00000000000000000000000000098800000000000000000000000000000000000000000000001d36c00000013000000000000002a6b600000000050a1aa400000000000005f0954a0000000000000000c90000000000000000000000000000000000004f0a4000000000000000390a60000000000000001383100000000000000000000534000000000000000000000000000000000000000000000000d05cf000000000270000000000000000000000000000df0000000000000000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c000000000000000000000000000000000000000000000000000000000000000007e000000103003fc0000000000000000000000000009c000000210000000000004a0000000000000000000030e0000000000000000000000000000000000000000000006100000000000001fa0000000000000000000000000bc000000000000000000000006c00008380202000000048000000000000000000001b000000000000000000000fa00000000102000000000000000000000000000000004a00000000000003f800001700000000000200007e0013400000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000000000000000000000000000023f1e8ec70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041800008500212be0000000000000000000000000000000000000000000000000000000000345a800000000000000000000000000000000000000000000000000000000000000000000000000000000000411f06a00218015e00b000000e3000000000b0b40008c000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5de000dc0000000000000000000000000000000000000000000000000000000000000c5623180000000000000000000000000000000000000000000000000000000000005d1bc0000000000000000000000000000000000000000000000000000000000001ba0000000000000000000000002d4000000001690000001680059c0000000021eb20000000000000000000000001259248e452100000000000002120000000000000000000038c2a16a95429d4c0000000000000000000000000000000000000000000000000000000000000006f351acd86d3730d84c1602feb3585f2f40000b2deec96600000000000001400000000015600556a80000002a14f3b41609060180000f41c2ac4c0500001e61e0b04800007b08c133a00001ee01000000000001c0000000000fe00000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000001400000000000000000000000007c00000000090000000000248000000000000000000001c0000000000000000000000170000000001e40400001e20010800000000070000000000ac00003c000000000000000d0000000000740000000006000003bd660000000000000001dc0000001da027d3e5f6000000000000000000008700000000000000d90000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000098000000000000000000000000000000000000000000000000056c0000001542800000000000000000000000000000330014400000000000000000093000000000000000058c400000000000000000000000008880000000000000480c000000000000000000000000000002c6004c0000110000006800000005e1000000000045d448800000000000001748087000000000000015400658000000000000000000000000000000000329d06e000000000000011c00510000000000000000574d80000000000000005a00000000000000000000000000000000000000000000000000077a800573b0000000000000000000000000000000000008bc6000007000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293969920 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293969920

def c_Sw_m5s3_4293969920 : List ℕ := [0x12ff0346fc04145c01a7500336010074090380ac0050ab04b76904a47507a0560120591592fd1582fb1575a61562f90bd2f70bc5c50790b10065eb0103f30aa2040253560a530301d05b0119870374c803e4b000349b0010af0047f00009db0ec00046f4561ad05c0391552a80212a51542a315315800e15b0b81570b715303915503a2ab0772a70765580b56a815200200b00503800900c5430a82ad02215d00800700a9330023f30aa2040250004090ad0381514070325ff1506a60782a80212a514f2a314e00200b0050382ab0772a70765560bb00900c5430a82ad02215d00800700a9330023f30aa2040254af0207f00009db0ec0006a91550ad03a14d69914c2a40212a914b3f914a6a51495f10b354814800200b4050270050385fd03f2ab0772a70762a307555405900900c5430a82ad02215d00800700a9330023f30aa2040254ad01b4a10b27f00009db0ec0006a91530ad03900e15b0ba1590741530591550291570315630b955504954f02854b0304130584050273ff01f3fb04060b0575fd03f5f70735f305615d0089330022040254bb0484ad01b4a70194a302f7f00009db0ec0000ad00503814715400e15314615b0b81570b71590b65580b556a0b415d00893300220402500041b40f4090030260262031452011441ff1431fd1421fb14120707060b0575fd03f5f30565f10b30ac0050b10065eb0380ab0393560a54bb0484ad01b4a302f4a10b249b0012090250af0047f00009db0ec0002040251402000261fd13f1fb13e20313d1ff13c2070700b10065eb03861201360601760000f3560a54c20094b600d4b000349b0012090257f00009db0ec0002040ab0390a620602620303c20103b1ff03a1fd0391fb0382090259db0ec0005eb2040380ab00800b00513b0ad13a6930aa0071395ea1380031375430a82ad02215d00893300249b0017f00009db0ec0003f32050aa0ab40800760000f0aa0050b10b14b00030af0047f00009db0ec0002050ac0090ab13615a00e15713515913415513315313256b13155f13055912f41a01440e0186120136060170aa00515d0080b10b19330024c20094b600d0af0047f00009db0ec0004092050ac0090ab12e2aa0212a912d2a712c2a512b2a312a0006932ac0aa12915a00e15912815712715512615312500054315c0a81241ae0161ad1231ab1221a91211a71201b30159870370002fe2fc2fa2f82f61b005d0a711f1ae0161b106e30001e2ff11e2fd11d2fb11c2f911b1a70725c511a1ad0711ab0b01a90af5b31192f70ae6fd1185d311772311647511546311445d1134831120580120570a661911160711060110f05d10e62710d44610c0b00703560a530301d1b301505b0119870374d606f4c803e4b600d4b00037f00009db0ec0005eb2070a601e30106e2f706d2f906c2fb06b2fd06a2ff0691b00161af0681ad0671ab0ad1a90ac1a706659610b30301d1b301598703700044705c0570a60ab34b0a534d0a634f0a73510a835310a3551092061089870373590aa9db0ec0003560a502620303c20103b1ff03a1fd0391fb0385ea0060b00050ad06575e1070ab02e7511063520ab3551053510f034f0ef34d0ee34b0ed3571042071032050029320374bf03d4b000349b0013590aa2090250af0047f00009db0ec00098703702620303c20103b1ff03a1fd0391fb0385ea0060b00050ab0547631020ad0a974a1012050029320372070a84c20094ab05549b0012090250af0047f00009db0ec0009873510f002620303c20103b1ff03a1fd0391fb0385ea0060b00050ab02e7511000ad0467440ff2050029320372070a74b00034a501c49b0012090250af0047f00009db0ec00098734f0ef02620303c20103b1ff03a1fd0391fb0385ea0060b00050ab0547630fe0ad0647460fd2050029320372070a64c20094a701949b0012090250af0047f00009db0ec00098734d0ee02620303c20103b1ff03a1fd0391fb0385ea0060b00050ab0477570fc0ad0467440fb2050029320372070a54b600d4a501c49b0012090250af0047f00009db0ec00098734b0ed0fa7ef0f97ed0f84460f73f200a0060f605a0f57f100149a0f49320379860f30ae0f27f30f17eb0f07e90ef7e70ee7e50ed7e30ec0009db0ec,
0x176804b61201375604760601760000f0aa0050ad05415b16a5b20715c50795ae08c5aa0965a80621590391b103c00900c5430a80b100615d0085eb01000700a9330023f30aa2040253560a505b0119870374c803e4c20094b600d4b305b4b00034af0204ad01b49b0010af0047f00009db0ec0003002f61ad0540bd2f801e2ff0342fb0422fd0e26fc0416fb0e105601205d02c59706745c01a75003305904e60100745b02345903544702b5aa0965a806240903874f08a74d05c73b02a2040253560a530301d05b0119870374b00034af0204ad01b49b0017f00009db0ec0003002f61ad0ad0541692aa0212a91682a71672a51662f801e2fd08b6f90cb2a307515200e1570dd1550dc2ff0342fb0422f703a6fc04145c01a05601275003305904405d02c60100745903545102d44702b40903874d05c74504673b02a0ac0050ab03b15b0db5a80885970665a00951590391b103c00900c5430a80b10062ad02215d0085eb0109330023f30aa2040253560a530301d05b0119870374b00034ad01b4a501c49b0010af0047f00009db0ec0003001a703b0d75c407205c01205909446909375d09260c09141409000400b5640e00570df00302615200e4820de47404a41a01440e0184080071570dd1550dc15b0db5d30da5b80d97760d876804b61201360601760000f1590391b103c00900c5430a815d00800700a9330023f30aa2040253560a505b0119870374d606f4c803e4c20094bd08f4b600d4b00037f00009db0ec0003001a70ab03b0050ab04b0ad02a76904a73a02b4750d744602c05c1655c40725970661a60161af0be1ad0bc1ab1641a91631b103c0b10065eb0103f30aa2040253560a51b30159870374c803e49b0010af0047f00009db0ec00045d2f703a0161ad0711af0d65b30615aa0d505c03a45707c74b0ca46e07d5fa0c97620541a70c54020c845b02374f0435fe03240608500400b00302641a01446206040e01840800761201375604760601760000f0aa0050ad03b1ab0c41a90c33010395560c75520c61b103c00900c5430a80b100615d0085eb01000700a9330023f30aa2040253560a51b30159870374c20094b600d4b00034af0204ab05549b0010af0047f00009db0ec0001590390161af08e1a70881a908d1ad08c1ab0d45bb04f5a904e5ab05f5af05e05801205d0a72f70ae45f05d7531620570412ff0d345c01a2fd08b2f90d22fb0d17070d07500336f90cf6f30ce6ef0cd41305846b04d6fd07b60100745b0234590354050273ff01f3fb04060b05775f06540903874f08a74d05c5fd03f5f70735f30560ac0050ab0391b103c0b10065eb0103f30aa2040253560a51b301505b0119870374bf03d4bb0484b305b4b00034af0204ad01b4a70194a302f49b0010af0047f00009db0ec0003011590390161a90891af0cc1ab05a1a70885d00875ac04c5a90cb0560120591616f81601ad0396fa15f05d0a72f715e45903574d0865fc02740404955407445707c45b02374b0ca74f0435fa0c95fe0324020c840608500400b2fd0842f90832ff0342fb04200302670e0826fc08148008046e07d41a01440e01845c01a4080075560c75520c677407f76205461201360601775002e60000f1b103c00900c5430a815d00800700a9330023f30aa2040253560a51b301505b0119870374d407e4c20094b600d4b00034af0204ad01b4ab0557f00009db0ec0003011590ab03915d5ad15c45c01a40800775002e60000f0aa0050ad02a73a02b44602c05c06e30001e2f706d2f906c2fb06b2fd06a2ff06959715b0b10065eb0103f30aa2040253560a530301d9870374b000349b0010af0047f00009db0ec0001b103c01e2f706d2f906c2fb06b2fd06a2ff0691b003b30301d9870370003001590ad03b0161af0681ad06759602c05c03a46e07d76215a61301441b0b445707c74b0a956b0b600200b00504940502744702b5fd03f73b02a5540741a70c51ab0c41a90c300900c5430a815d00800700a9330023f30aa2040253560a51b30159870374c20094ad01b4ab05549b0017f00009db0ec0003001b01590ad03b01e2ff0c22fd0c12fb0c02f90bf2f70be1ae0161ad03930301d1b301598703700046f4563001b01aa1a81a605c03a01e30107b,
0x145102d7450505f40513fc05254c05315200e15b0e65670a34170a260f0a175e04d46a04f5ba0e515502954f0283ff01f5f70367460244520455a206300400b00302641a01440e01840800761201360601760000f0aa0050ad01e30001d15903900900c5430a80b100615d0085eb01000700a9330023f30aa2040253560a54c20094bf03d4b600d4b00034a70194a501c49b0010af0047f00009db0ec0001a91560590200244520eb7470366f20ea5f601f3fe02854e02915400e15b09f2aa0212a517d1530592a317c6a70a05550496a517b4070324050275ff0435fd08674e02374c03545a05f45804e2a90e96ab0e840b09860309775205d45e05e5ae08c5aa0965a80621570312a709c54b03069b09b00400b00302641a01440e01840800761201360601760000f0aa0050ad01e30001d15903900900c5430a80b10062ad02215d0085eb01000700a9330023f30aa2040253560a54c20094b600d4b305b4b00034af0204ad01b4a701949b0010af0047f00009db0ec0003fa1ad05901b0161af08e1ad0621a90631a70955bb04f5a904e5a30455a104405801205d0a72ff0d30570412fd08b2f90d22fb0d17070d02f703a45c01a7500336fd07b6f90cf6f30ce6ef0cd41305860b05746b04d75f0656010074090381ab06045903574d05c4050275fd03f4530247470643ff01f5f707345102d7450463fb0405f305630001d1b103c2040253560a51b301505b0119870374bf03d4bb0484b00034ad01b4a70194a501c4a302f7f00009db0ec0000ad01e0e22fc01e6fb0e12f917a2ff0342fb0426fc04105601205d02c44702b5aa08d5970ac45b02374f08a73b02a0590455a20631a80161af0551ad0542f703a45c01a7500336010074530244090381ab0607470640ac0050ab0471a703b1b103c0b10065eb0103f30aa2040253560a530301d1b301505b0119870374b00034af0204a701949b0010af0047f00009db0ec00030001d0ad59602c05c01205704c45c01a75003305904460100745102d44702b40903874504673b02a5ad05a5a00a42040253560a505b0119870374b00034a501c49b0017f00009db0ec0001ab0ad06017944f09974309a5f20403fa03054a03115600e15502915305354f02854d0523ff01f3fd0515f70365f505074602474402d45204545004405801205d0615b20b059e17846206015b17705704c5ad05a5a20e75a00a41aa0161a906675604700400b1af0551ad0540030262f703a41a01440e01845c01a4080071a703b61201360601775002e60000f1590391b103c00900c5430a815d00800700a9330023f30aa2040253560a51b301505b0119870374c20094b600d4b00034a70194a501c4a302f7f00009db0ec0003000ab0471762aa0212a30752a90782a71756b717415200e15717315b0e61550292a509e5670a36a70a054f02869f09d4170a24070323ff01f60f0a15ff0435f703675e04d74e02374602446a04f45a05f45204505801205d0615b20af00400b05708700302648008041a01446206040e01840800777407f61201375604760601760000f5d10895ba0e55aa08d5a20631590391b103c00900c5430a82ad02215d00800700a9330023f30aa2040253560a505b0119870374d407e4c20094bf03d4b600d4b00034af0204a70197f00009db0ec0003001a90ab0660d545b02374f0435fe0324060a06a60782a80212ab09f15a00e1550292a509e54f02869f09d3ff01f5f70367460244521721530532a30e454d05269d0e33fd0515f505074402d4501711570312a709c54b03069b09b3fb0405f309a74209944e17000400b00302641a01440e01840800761201360601760000f0aa0050ad02a73a02b44602c05c0c22fe01e2fd0c12fb0c02f90bf5ab0d65a316f5a116e59f16d59706815903900900c5430a80b10062ad02215d0085eb01000700a9330023f30aa2040253560a530301d9870374c20094b600d4b00034af0204a70194a501c4a302f49b0010af0047f00009db0ec0003002f61af0550bb15400e15716c55708555b16b15305955504940502740703240b0985fd0865ff04360309774c03574e02375205d45804e45a05f45e05e00400b05801205707a00302605d06147404a41a01446206040e018408007,
0x109f15a00e2aa0212a90e91550292a509e1530532a30e46ab0e854f02869f09d54d05269d0e340b0983ff01f3fd0516030975f70365f50501570312a709c75205d74602474402d54b03069b09b45e05e4520454500443fb02005801205704c5ae0d45ad05a5a20e75a00a41aa01505d0a700400b2fd0842f90832ff0342fb04200302670e0822f703a6fc08141a01440e01845c01a40800761201360601775002e60000f0aa0050ad01e30001d1590391b103c00900c5430a80b10062ad02215d0085eb01000700a9330023f30aa2040253560a505b0119870374c20094b600d4b305b4b00034a70194a501c49b0010af0047f00009db0ec0000000161ad0791a90891a70da1af0cc5c407a5d00875d20df5ac04c05601205901b05d0a72fd0842f90832ff0342fb04270e0822f703a6fc0814820de48008047404a41a01445c01a4080077760d877407f76804b61201375002e60000f0aa0050ad01e30001d1b103c0b10065eb0103f30aa2040253560a51b301505b0119870374d606f4d407e4c803e4c20094b000349b0010af0047f00009db0ec0001aa01518815400e1530e015b0ba5670a35650905630b94170a241509141305860f0a160d09260b18775e04d75c09375a18646a04f4680944661855ba08e5b81845b61831ae01b15703154b0303fb02000400b00302641a01440e01840800761201360601760000f0aa0050ad01e15903900900c5430a80b100615d0085eb01000700a9330023f30aa2040253560a54c20094bf03d4bd08f4bb0484b600d4b000349b0010af0047f00009db0ec0001aa05901b09944e18274309a6ee1815f20400aa0050ad01e30001d0b10065eb0103f30aa2040253560a54a302f49b0010af0047f00009db0ec0003fb0590200eb6f20ea4530247470365f601f3fe02854e02915400e15b18056509041509160d09275c0934680945b80d915305354d0523fd0515f505074402d4500445a00951a60161a90201ad01b15703154b03000400b00302641a01440e01840800761201360601760000f0aa0050ad01e30001d1590391b103c00900c5430a80b100615d0085eb01000700a9330023f30aa2040253560a51b30159870374c20094bd08f4b600d4b00034a70194a501c49b0010af0047f00009db0ec0003fa1ae1aa05901b17f6f017e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293969920 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293969920) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293969920 12 c_Sw_m5s3_4293969920 (by decide +kernel)

theorem lb_m5s3_4293969920 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293969920 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293969920 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293969920

def f_m5s3_4293967872 (x : Fin 5 → Bool) : Bool := (4293967872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293967872 : List ℕ := [0x1000000000b50000000000000000000000000000000000000000000000000000000000000a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048800000000000000000000000000000000000000000000000006e004dc0000000000000000000000000000000a5000000000000000000000000000000000000001a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d360034000000000000000000172b893494000000000001d00000000000000000000000000000000000000000000000000000000002100000000000000000000084800000000000000000000000000000000000000000000000000000000000000000000000064000097000000000000000000000000000000000000000000000000000000000000000000000000000000000058012d004b00000000000000000000000000000000000026a00000000000000029c00000000000000000000000000000000000000000000000000000000000021400000925600000025400000007800004d00000000000000000000000000000000000029600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000618000000000000000000000000000000000000000000508000000998000000000018a00000000000990000000191b00000004c40000000000000000000000000000103340d888432110480008b8000000000000000000000000000000000000000000000000000000022600000000000000000000000022c000000000000000000000000000000000000000060400005f2588e00000000000000000000000000000000000000000000000000000000000000097003323a00000000000000000000000000000000000000000027c0000000000000000f400c058eba000000000000000000000000196675899a3800c3df95079005f40000000000000000000000000000140004fc0000000000000005c000000000000000000000000000000a400000000000000000000000000000002829f9cdb6fe000000000000000000000000001781d002be000000000000000000000000000009c0ec0000000000177000009a000000200ff7f3f5f80094ca2440067000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046250da0000000000000000000000000000000000000000000005b001bcaa0000000000000000000000000000000000000000000000000000000000000000000000000000483040000281ae00c200000000000000000000001460000000000000000000000000000000000000000000000000000000000000000030400000000000000000000005100000000000000ba92000005a2a2f58c0000000000000001acbb5ba124eaf0a84c5806070101a08,
0x1000000000000000000000000000000000000000000000000000000000000000002d40000003012a0000000000000000000000000000000000000000000000000002780000000009c00000007500000000000000000000000000038000011e0043c00bf650014e0000170e8000000000000000000000000000000000000009e800000000000000000002e6000000000000000000000000000000000000a6000000000000000000000000000001c40000004eed200000000000000000000000000000000000063000000000000000000000000000b2ce80000a9938000000000000000000bc0000000000073000000000001f6530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000094000000000000000000000000000000000000000000000000000000000000000000023c0000005ec50000000000000000000000000000000000000000000000000053000000000000000000000000000000000000000000000000008f800018300000017c000000000000009e00000000000000000000000000000000000000a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030800000000000000000000000000000000000000a3000000123000000000448000000000a8008d68e14000000000000000000000000000004b73a0800000020e42000016400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000007800000000000000000000000000000000000000000000000000000000000000000000000000000270000000f2003b80000000000000000000000000000000000000000000000000a8800000000000000000000720000001ee0000000000000000000000000000000000002000001ec0000001d800198000000000000000000000000000000000000000000a7800000000000000000002e800000000000000000000000000000000000000000014a000000000f100000000000000000000000000000000700000000000000000000000000000000000000000000c400000000000778000000a40000000000000000000005366b40000000003b400002e800000000000000075800000000000000000000000000000000000000000000000000000000000000000000000000000000002251188000000000000000000456280000000000000000000000000000000000000063b54000024920ac0000000000000000000000000000000000000000000000000000000064624005100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064800a400000000000aa00000783b800ec00000000000000000000000000000000000000000000171000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc802dccd0000000000000001886d00000000000000000000000000000000000000000d94f1c8000000000000000000000000000000000000000000000000000000000000349360000000000000000000000000000000000000000000000000000000000001260000000000000000000000002c35e000000160ae0000162ad800015a000020e3100000016700000000000001b1198d46cfeb2000000000002d9f000000000000000000000583e5f4ad562ad5400000000000000000000000000000000000000000000000000000000000000034231f8fa453e2a6eb6cab566ed6baad60000000592aeb300000000000001108743214d49a4ca60c280409828e57263d1e6f50100000e21eab8560300001c21402830000072044240700001ca01000700000000000000000000000000000102000000000004040000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001400000000000000000000000025e00000000143000000000178000000000000000003801e000037c001f000000000000000000000028400000000000b7800000000000000000000c8000037800000000000001b8000000000000000000005a0000375140000000000900001b83e00001b60b743a5d40000000000000000b01e000000000000000000000000000000000000000020800000000000000000105000000000000000000000000000000000000000000000000000000000000000002740000000b836000000000000000000000000000000000000000000000000000000000000000000034c00000008c3000000000000000000000000000000004c0000000000000000000015000000000000000600000000000000000000000000000083000017a00000001a128000000001ccd67b000000000000000000000000000000000000005340000000000000b9000000000000000000000000000000000000000ca000000000000000000000000000000000000002f801880000000000000000000000000000000000a08bc300000000000000005e51400000033c00001109a8800000000000000fc000000000001771800006900000011800000000000000000000000000000000000000000000000000000000000000000002170c00000000000000010d870000000000000000000000000000000000000000000000000000002d00000002486a00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293967872 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293967872

def c_Sw_m5s3_4293967872 : List ℕ := [0x115702b3f30670ad0253f606b1550bc2ad01015d01193300120402a4ca00f4c200949f00849b00a0af0027f00009db0da0005ef5462a215a15800503f1352a80122ab08d69608c0040072a707f00904a5430b600304942201861a01a0aa0030b10165eb0350ad0253f30675ee0312a508057308b5470532ad01000700693300120402a4ca00f49f00849b00a0af0027f00009db0da0003f72a215702b02b2070aa2030432010421ff0411fd0401fb03f5ea0160b006849b00a20902a7f00009db0da00020402a13420202b2011331ff1321fb1311fd13060f12f60506a5f308a5f10bb5ef0250ac0030ab0682070af3560a94bf12e4b501e4a302c4a108949f00820902a0af0027f00009db0da0002040b006812d1fe02b20112c1fd12b20312a1fb12961a01a6120176060244ca00f4c20094b600e20902a7f00009db0da0002062040ab0680246070230aa00340f0ae0b10300080070050883f90b50ad0685480b915b0b80030821590815ea0671570db6930b72ad01015d0110070069330014b600e49b00a0af0027f00009db0da0003f32a220506712858105243001c62801d0aa0030b10300080872aa0120ad0682a90862a70852a50842a30692ad0105ea0679330014d801b49b00a0af0027f00009db0da0006923f320515b0b801d62901c0aa0034310520b10300080070050815801270ad0680070065ea0679330010030825430ba4d801b49b00a0af0027f00009db0da0006923f320515908112615200d1550835420810040070090b50030826930b72ad01015d0110070061570db9330010003f93f32a220515a1580b50b82aa0122a90b72a71252a51240006932ac2a20b70b915400d15312300054815c15a1581560b91225480b915400d1530b50003f92a215c15a1581560090b501d62901c0aa0034310520b10300080db5801210ad0685ea0679330014d801b49b00a0af0027f00009db0da0003f32a22051570db0122ab0b82a90b76920810040070031202a50802ad0100070065430b62a707f0009323f32a21570080db11f55f11e15400d1530b500040f2a215c15a1581560090ae11d7030512fe0142fd05070e0b45bf11c5b311b2fb0482f90477160b305800c0570342f70b25c704630301305b00b98703c00047746f4633001a705c0ad11a1aa0051ad1191af1181a907e1a70b11b300498703c0002fe2fc2fa2f82f61b005d0ac1175d411605c03398703c0004854313011b10ab1151a60051b10333000142f91142f71131af1122ff1112fd1102fb10f1ad0661ab0b01a90655b310e5cd10d71d10c5cf10b71f10a46310947d10847f10705800c0570aa05d1066071056211046231034461020b00af3560a93030131b300405b00b98703c4d21014d01004b600e7f00009db0da0005eb2070aa0143010332ff0452fd07d2fb07c2f90442f707b1b00051af0ff1ad0fe1ab0fd1a90fc1a70fb5960fa3030131b300498703c00044705c0570aa0ae34b0a934d0aa34f0ab3510ac3530f93550f82060f798703c3590ad9db0da0003560a902b2030432010421ff0411fd0401fb03f5ea0160b00030ad02f75a0f60ab0197570f53520ae3550f43510de34f0dd34d0dc34b0db3570f32070f220500193203c4bb02e4b600e49b00a3590ad20902a0af0027f00009db0da00098703c02b2030432010421ff0411fd0401fb03f5ea0160b00030ab0227630f10ad06474a0f020500193203c2070ac4c20094ab06349b00a20902a0af0027f00009db0da0009873510de02b2030432010421ff0411fd0401fb03f5ea0160b00030ab02d76b0ef0ad04f7420ee20500193203c2070ab4ca00f4a302c49b00a20902a0af0027f00009db0da00098734f0dd02b2030432010421ff0411fd0401fb03f5ea0160b00030ab0227630ed0ad02173e0ec20500193203c2070aa4c200949f00849b00a20902a0af0027f00009db0da00098734d0dc02b2030432010421ff0411fd0401fb03f5ea0160b00030ab0197570eb0ad03e73c0ea20500193203c2070a94b600e49d03d49b00a20902a0af0027f00009db0da00098734b0db0e97ed0e87ef0e73f20e64460e50060e405a0e37f100a49a0e293203c9860e10ae0e07f30df7eb0de7e90dd7e70dc7e50db7e30da0009db0da,
0x10003002fb2f81b01aa1a606b16805600c05904d45303744b02874705e73f0213560a905b00b98703c4a703649f0087f00009db0da0006f35a359b0ad05c08200d15304b1550562a20673f20350090305ea01615d01193300120402a49b00a7f00009db0da00015a1581560b106b0681a70820003002f91b01aa0681673f606b3541665ee0ce0b00030ab0190ad02f73f16575701f75a03844b16446306f46609b05c1635b71625b206559a03a1a806820402a3560a998703c4bb02e4b600e49f0080af0027f00009db0da0002f91b01aa1a606800c05703405905d47602044905c76a09c73d03e0ac0030ab01761b01861301542304941b0270020070050d06960cf2a40122a716105d0b12ab1602a915f3f70310b10ce5ef03f2a304b00905257306c56b05415200d15b0cc1550922f70811ab03959f15e15907115709a5c704659804c2ad01015d01100700693300120402a3560a905b00b98703c4ca00f4c200949f00849d03d0af0027f00009db0da0003002f91b01a70820525800cd43001c62801d0aa0030ad0255ee0313f60295470c50b103020402a4d801b49f0080af0027f00009db0da00015300905201d62901c0aa0034310520b103000804b2a20122ab15d0ad02f75a03846609b05c0b25b715c2a915b2a715a2a51595800cd15200d15b0cc15709a1550921590711a60051af1581ad1571a91562ad01015d01193300120402a3560a91b300498703c4d801b4bb02e0af0027f00009db0da0003002f71b01aa0811551ae0051ad1541b300498703c0002f91b01aa1a81a60680ca1ae0051ab0bd5b20c91a70461ad0961a90cb5c60345be09405600c05d0ac05905b7001532ff0517020c82fd05070e0c72fb0482f90472f70557160c61b10ab1b300405b00b98703c00048547746f46346043142341b40f40d30104308d69608c2aa0122a909900400700904a5430ba00302741a0156120170aa0030b10165eb0350ad0253f30672a70982a509756b05a5470595ee0312ad01000700693300120402a4c200949f00849b00a0af0027f00009db0da0003f72a215904200d15506e15305456a02700200700503f0090ae41a01540e0236120176060240aa0030b101615702b5eb0350ad0253f606b3f306715d01100700693300120402a4c20094b600e49f00849b00a0af0027f00009db0da0005ef2a215a15803f0051ad0961a90951a70461af0ca5be0945c60345b20c905600c0591526ea15105d0ac2ff0512fd0502fb0482f90472f70557020c870e0c77160c61b10ab30004246915075d14f45d14e60c14d75114c1ab0404530377470c341414b60014a5f60c26b41494081483fe0c144d1472aa0122a514655814554e0c07411442a70902a906d6c208f6ba08e57309356b06e15400d1530c554603f44b02873f1430090ae48405843001c47602042201846e02641a01546201f40e02377805762801d76a02d61a01a7620226120177560196060245f00c40aa0033f80880b10165480b95eb03515702b3f30670ad0253f606b2ad01015d01193300120402a3560a91b300405b00b98703c4d801b4ca00f4c20094bd1424b600e4b11414a70364a108949f00849b00a0af0027f00009db0da0005ef2a215a15800503f0142f707b2f90442fb07c2fd07d2ff0451b004230301398703c00046845c44c3001aa1550ab0421401ae0051ad0661a90655a20705b306f05c00c0590424530377470c35f60c23fe0c100400700904a0030273f306741a01546201f0570412a305656b06e54e0c05430836120177560191a709200700693300120402a3560a91b300405b00b98703c4c20094b600e4a70367f00009db0da00046845c44c3001b01aa1550ab04213f1ac0051a913e1af13d5ad13c5b913b1b300498703c00046845c44c1b01aa1a60590420142fb0482f90472f70552fd0502ff05171609170e0bf7020be47602046e02646201f76a02d7620227560193560a930301398703c4ca00f4c20094b600e7f00009db0da0003000ab05704113a05800c05d1395a213859b1370570345c70bd05b00b98703c00047745244a1ab0401362a40122a70902a906d6c208f6ba08e42201841a01561a01a6120170aa00357306c56b0540b10162ab08d15200d5eb03569608c,
0x107459f06259b04d59905d5b107370105b05800c05701646703846103244f06144b02844905c05d03575b02f75507274304f73f02173d03e0ac0030ab01a61b0184230490020070051843f703100904a5ef03f3f30672a30565460bc54308357303715b0360b100a00700693300120402a3560a93030131b300405b00b98703c4ca00f4bb02e4b501e4a302c49f00849d03d0af0027f00009db0da0001581550310142f90442ff0453010331b00051af0791ab0391a903a1a704c1ad0782fd0772fb0762f70755b707459f06259b04d59905d5b107370105b05800c05701642304900200700504e40d03b60506a05d0353f70315ef02500905246703846103244f06144b02844905c75b02f75507274304f73f02173d03e0ac0030ab04055c1835730370b100a00700693300120402a3560a93030131b300405b00b98703c4bb02e4b501e4a302c49f00849d03d0af0027f00009db0da0001581530250902a60122ab0d32a906d2a50cf6c208f6ae1826ba08e6970d03f70315ef03f2a304b56b05455f18100400700303442201841a01540e02357303700905261a01a61201760602415b0362ad01000700693300120402a4ca00f4c20094b600e7f00009db0da0001581530ab04008b15600d15509315306c15b03615d01193300120402a0005731580370872aa0122a90862a70852a508400904a3f30672a30695430d52ad01093300120402a00015b03608700904a2aa0123f30672a90862a70852a50842a30695430d515a00d15708b15509315306c5720492ad01015d01193300120402a00042340f1580030340161ac0051af0a82fe0142fd0503010d42fb0482f90472f70551b11801a90951a70461ab0407160915c603445303747602076a09c74705e44b02873f02161b0180b100a20402a3560a93030131b300498703c4ca00f4a703649f0087f00009db0da0004220ad05c05701617f1aa0051ad09e1a717e1b117d1a917c5b609b5a20701af0a75b00a646703846103240d03b45303775b02f75507260506a74705e20402a3560a91b300498703c4bb02e4b501e4a70367f00009db0da0003f60ad05d0350162fd0503010d42f90472f70551a70467160915c603405600c1ab0400590a505d0704760204570a445303744b02876a09c74b06474705e73f0210ac0030ab01a61b0185a60a35a309e0b100a20402a3560a905b00b98703c4ca00f4ab0634a703649f0080af0027f00009db0da0004221b01ad01617b6af0d32aa0122a906d6ba17a2a707f2a50800020070050a20090292a305f54a0a154705315601640e02360617975701f4630be3f90c415903041a0156120d276302646f0947030515f10bb15b1785bf0962fe0142fb06b1ab03959f1771a704c5991763fb0a03f70315f308a5ef0252ad01000700693300120402a3560a930301398703c4c20094b600e4a302c4a108949f0087f00009db0da0003002fc2f82f61b01ad0ad05701604e00400740d03b00302700902960506a3f70422a306056b05a55c09f54705900700693300120402a4b501e7f00009db0da00041b1590ad03006e15400d15305456a0270020070050880090ae2a30165480b915d01100700693300120402a00041b40f3f815a15815601604b00905215200d15505615d01193300120402a0003f82a315a15815601600d15304b15b06915906015705f1550562a20673f20350090305ea01615d01193300120402a49b00a7f00009db0da0000b100a0030ab0190ad05e75701f74603746306f45207005c1755b20665a309e1ac0051af1741a90503560a91b300498703c4b600e4a70360af0027f00009db0da0003002fd2f81b01aa1a60b005017345a17274f17105600c05904d44b02873f0210ac0030ab08205d07e70f0506fa1705bf0cb5aa16f59a03a3560a905b00b98703c4af16e49f0080af0027f00009db0da0003002fd2f81a90b00500b405800c46e0260570417620223560a905b00b98703c4c20097f00009db0da00070e5be3000ab05c0820b305800c47602005704176a02d0aa0030b106b0ad08215b16d5a216c05d07e1570d115909d5c709559a03a1a80051af16b1ad16a6f216971704893300120402a3560a91b300405b00b98703c4ca00f0af0027f00009db0da,
0x10142f707b2f90442fb07c2fd07d2ff0453010331b000005d01130301398703c0000000051af0791ad0a31ab0391a903a1a704c5b70745a70a559f06259b04d59905d05800c0570bf46e0267620d246703870f1886130154570a444f06144b02844905c75b02f41b03074b06474304f73f02173d03e0ac0030ab00130001005d01115800d0b100a20402a3560a91b300405b00b98703c4c20094bb02e4ab0634a302c49f00849d03d0af0027f00009db0da0001b000007a75403260403b46004340c04e00400748405843001c47602042201800302746201f40e02377805762801d76a02d61a01a46e02676202241a0156120177560196060240090293f70422a306056b05a55c09f54705915800d00700693300120402a3560a94d801b4ca00f4c20094b600e4b501e7f00009db0da0003010ab0010d900400700302741a0156120170aa0030ad06474a0a44560a505800c0571875a60a31ac0051af0a82fe0142fb06b2fd0502f90682f70811a70711a909d1ab0d805d0112aa0122a90990090293f70422a70982a50972a306056b05a54705915800d0b100a2ad01000700693300120402a3560a93030131b300405b00b98703c4c20094ab0630af0027f00009db0da0003001b00100a75b00a61ae0051ad0d92fe0142fb06b2fd0502f90682f70811a909d1ab0d81a70711b10d730104346103275507a60403b40c04e00400700302748405843001c47602042201846e02641a01546201f40e02377805762801d76a02d61a01a7620226120177560196060240aa0030ad0352aa0122a90990090293f70422a70982a50972a306056b05a55c09f54705915800d0b100a2ad01000700693300120402a3560a93030131b300498703c4d801b4ca00f4c20094b600e4b501e0af0027f00009db0da00005d01100d15503115302500015800d09a1a60051ad0661ab0b01a90651b10d71af0a73010435b00a646103275507a60403b40c04e0040070030345b306f0090293f702b2a305f55c0d654705348405843001c47602042201846e02641a01546201f40e02377805762801d76a02d61a01a7620226120177560196060240aa0030ad01605c03715600d15b0360b100a15d01100700693300120402a3560a91b300498703c4d801b4ca00f4c20094b600e4b501e0af0027f00009db0da00015815415200d0d11a80051af0a82fe0142f90681b11861ad0782fd0772fb0762f70751ab03959f06244f0617431855b107370105b5f20a005800c0570413fa0a254a0a11a70ad30104346103275507a60403b40c04e00400700303400902948405843001c47602042201846e02641a01546201f40e0233f702b2a305f55c0d654705377805762801d76a02d61a01a76202261201775601960602415600d0aa0031530250ad01615503115b0360b100a15d01100700693300120402a3560a93030131b300405b00b98703c4d801b4ca00f4c20094b600e4b501e4a302c0af0027f00009db0da00015805c0370142f90442ff0453010331b00051af0791ab0391a903a1a704c1ad0782fd0772fb0762f70755b707459f06259b04d59905d5b107370105b05800c0570164230495730374610327550720020070050a23fb0a05f308a05d0350090293f702b2a305f54a0a154705315600d46703844f06144b02844905c15302515503175b02f74304f73f02173d03e15b03615d01100700693300120402a3560a93030131b300405b00b98703c4bb02e4b501e4a302c49f00849d03d7f00009db0da0001580ad0160142f90442ff0453010331b00051af0791ab0391a903a1a704c1ad0782fd0772fb0762f70755b7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293967872 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293967872) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293967872 12 c_Sw_m5s3_4293967872 (by decide +kernel)

theorem lb_m5s3_4293967872 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293967872 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293967872 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293967872

def f_m5s3_4293970944 (x : Fin 5 → Bool) : Bool := (4293970944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293970944 : List ℕ := [0x1006dc0000b31a4000000000000000003620000270000039000000000000000000002ce0000384018d0028800000026c0000000013a0000002411f8f4763800a2d128742a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9800000000000000000000000000000000000000000000000008f0057c00004f0000000000000000000000000ba000000000001ac000000000000000000000000000000000000000067c000000000019e738000000000000000000004b9819801e0000000000000000000aa000000000000000000000036a0000000000000000000000001aa0000000000000000000000002fb5e001fc00006a00000000000182c0a6d3000000000000f2000000000000026000000000000000000000000000000000000000000025c00000000000000000000978000000000000000000000000000000000000000000000000000000000000000000000cb938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074015700558000000000a600ae000000000000000000000000000000000000002f000000000000000000000ba80000000000000000000000000000000000000000000000000000000000000000164000000000000000000003b80000000000000000000000af00000000000002620000062aa00aa002a6000000000000000000000000000000b800015b000000000000000000000000000000000000690000000000000000000035200000000000000000000718000000ad000000000002d6000000000000000000000cd740000005640000000030200000000000ac0000128300ac74391c0dc6c009e000000000000000000000bc850000000000000000000000000000000000009b8000000000000000000027600000000000000000000000000000000000000000000000ca800000000000000000000000000000000000000000000000000000000000000000006600195e6000000148000037dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007977000000000000000000000000000000000000000000000628a20048218c600000000000000000000005fc000076bac0000000000000000000000000008441b08030800000000000000000000000000000000000000000000000000000000000000000b05a00000000000000000000000000024b2491c8a420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a200002640000000000000000000000000000000000000000000000000a40fd1a0000000016f000000000000000000000000000000000000000000000000000000000000000000000000003d8000000000000000000000000000000056800004d1892c460000000000000000007d00630b0000000000000000001b4d25b800000000346000000001b3d15b400000000000c2a5800017c27942d400006c8016c00002fd505f53e9cba0e03c500a030102608,
0x100000000000000000000000000000000000000000000000000000000000000000000000000188800000000000051b78000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000f1ba000000000000036000000000000000000000000000000350000000004d800911a000000000000000000000005500001d200000000000000000000000000000000b4000033d8c01bb000000000006b80000000000000000035e000000000000000001640000000000058800000059401b90000000000000000000000000008280000000046a36000000000cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a400005c0000000001d400000000000000000000000000000000000000000000000000000000000029200002380000000007c0000000009fb90000000000000000000000000000000000005d8000000000000000001b20000000000000000000000000000000000000000000000000000000000681ee000000000000000152000000000ae00000000000000000010000003200000002e1800000000000000000000000460000150b40000000000000000000000000000000001b60034400000000000000000350000000000000036001a700000014a0000000006380000000021000cc3f1d400000000000006b80000000000000cb832200000002268e00001b8000000000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000011100434000022000000000000000000000000000000000000000000038800000000000000000000e000000022c000000000000000000000000000000000000000000000000000000002b8000000000000000000034c00000000000000000000000000000000000000000030a260061a2a00878021600000000000000000000000008a00000000110000000000000000000000000000000003c00000000000870000000d680000000000000000000358000000000000000000003780000000000000008500086000000000000043000000000000000000000000000328000000000000000000000000000000000000000000000000000000000000000000000000000000275399c0000000000000000000000000000000000000000000000000000000000000bdbbc0000c83771e00000000000000000000000000000000000000000000000000000000cc80000520000000006de0b06000000000000000000000000000000000000000000000006d00128dc000000000000000000000000000000000000000000000dc00000000000000000060000e2000000000000000000000000000bd398c80049801240000000000000000000058801eb8ece66f3400000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c58000000000000000000000000000000000000000000000000000000000000003e156f90000000000000000000000000000000000000000000000000000000000000e8d280000000000000000000000000000000000000000000000000000000000004a80000000000000000000000000000000000000000000000000000000000009693000000061c0000000000000004fd794043cf800000000000bd8b80000000000000000000177188cae16eb65a8000000000000000000000000000000000000000000000000000000000000001752c974c0f0beec6680000006764b13910000001880000000000000000006331588c345150e8733e5197e7b681e9cb13894500400004046ab91380c00008006c12120000206100581c000082004006c00000004a0000000000000000000049c0000000000126000000000000000000000000000000000000148000000000000000000000000000000000000000000000000000070000000000005400000000000000000000001ac0000000009200000000000000000000000000000001580000000000076000000000002b0000000001fe0500001fc00000000000000001a00003f400000000000000d0000000006740000000011600003f08e0000000001100001f6c800001f40c83c22120000000000000000daf195800000000000008200000000000000000000002520000000000000000012a000000000000000000000000000000000000000000000000000000000000000001640000000007a000000000000000000000000000000000000000000000000000000000000000000029c0000000bc42000000000a146268000000000000000000000000000000000294017900000000000000b800bb80000000000000000000000000000000000000000000000000000038000b30000000000000000a0d080000000000000000000000b09600000a60000000240a80000000000000000000000000000090167a00000000000000000000000000000000000f801a6000000000000000001ab0000000000000000cad5000000000000005b005c400000000000001d88ad20000000000000001920000000001481003266100000013d000000000000000000400000000004d400000000000000000000000000000000000267320000000000000000009a00000000000000000000000000000000000000000000000000000000000000020f2c00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293970944 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293970944

def c_Sw_m5s3_4293970944 : List ℕ := [0x12a800e2a50be2ab0242a70326a60310040070090ca5430bd00302f4060175fe0140aa0030b10135eb02a3f305f0ad02155703054704e2ad00f0070069330012040264ae00449f01049b00b0af0027f00009db0f90005ef2a215703500515503e15302256a03d55602f0020070050c65480c10090b941a01c4060176120205fe0140aa0030b10135eb02a0ad0213f305f15d00a0070069330012040264c200d4ae00449f01049b00b0af0027f00009db0f90005ef3f82a215a1581560270272070b52030392010381ff0371fd0361fb0355ea0130b006049b00b2090267f00009db0f900020402615b20202720115a1ff1591fd1581fb15761108b5fb0155f30c95ef0215ed0c80ac0030ab0602070ba3560b44c10294ab00c4a308a49f01049d0c72090260af0027f00009db0f90002040b00601562000271fd1552031541ff1531fb1526120205fe0144c200d4ae0042090267f00009db0f90002062040ab0600145ff0170aa0034070b90b104b0080070050c63f90bc0030885480c115b0c01590870ad0601570fa6930bf5ea05f2ad00f15d00a0070069330014ae00449b00b0af0027f00009db0f90003f32a220505f15157215042204d61a03c0aa0030b104b0080c52aa00e0ad0602a90c42a70c32a50c22a30892ad00f5ea05f9330014ca02849b00b0af0027f00009db0f90006923f320515b0c00145ff0170aa00340701f0b104b00800700508754314f0ad0600070065ea05f93300100308855604c4ae00449b00b0af0027f00009db0f90006923f320515908714e15400515314d5420870040070090bc0030886930bf2ad00f15d00a0070061570fa9330010003f93f32a220515a1580bc0c02aa00e2a90bf2a714c2a514b0006932ac2a20bf0c115400515314a00054815c15a1581560c11495480c11540051530bc0003f92a215c15a1581560090bc14841a01c6120200aa0030b104b0080fa56a1470ad0605ea05f9330014c200d49b00b0af0027f00009db0f90003f32a22051570fa00e2ab0c02a90bf6920870040070031462a71452a50be2ad00f0070065430bd0009323f32a21570080fa00515504a1530bc55701f0004072a215c15a1581560090b91442aa00e2a91432a71422a51412a31400006d02ac0b813f1aa0091af13e1a713d1a90861ad0bb1b30089870340002fe2fc2fa2f82f61b005d0b713c5d413b05c05c9870340004854313011b10b601b30105c2f903b2f705e1b00091a713a2ff1392fd1382fb1371ab1361a90855ab1351af05d1ad0845d31345cd13371f1325cf13145b13048312f47d12e47f12d0580120570b505d12c5ff12b62712a6211296231284461270b00ba3560b430301a1b300805b0119870344d60494d21264d01254ae0047f00009db0f90005eb2070b51241ae0091ad1231ab1221a91211a71201b105c30001b2ff11f2fd11e2fb11d2f911c2f711b59611a6e611930301a1b300898703400044705c0570b50b934b0b434d0b534f0b63510b73531183551172061169870343590b89db0f90003560b40272030392010381ff0371fd0361fb0355ea0130b00030ad05b75a1150ab02374f1143520b93551133510fd34f0fc34d0fb34b0fa3571122071112050019320344bb0484ae00449b00b3590b82090260af0027f00009db0f90009870340272030392010381ff0371fd0361fb0355ea0130b00030ab02e7631100ad04774a10f2050019320342070b74c200d4ab00c49b00b2090260af0027f00009db0f90009873510fd0272030392010381ff0371fd0361fb0355ea0130b00030ab02374f10e0ad01e74610d2050019320342070b64ae0044a701949b00b2090260af0027f00009db0f900098734f0fc0272030392010381ff0371fd0361fb0355ea0130b00030ab02e76310c0ad03a73e10b2050019320342070b54c200d49f01049b00b2090260af0027f00009db0f900098734d0fb0272030392010381ff0371fd0361fb0355ea0130b00030ab02374f10a0ad05a7401092050019320342070b44ae0044a104649b00b2090260af0027f00009db0f900098734b0fa1087ed1077ef1063f210544610400610305a1027f100b49a1019320349861000ae0ff7f30fe7eb0fd7e90fc7e70fb7e50fa7e30f90009db0f9,
0x104346907045301d44d06e44b04275b05b7610a075d0a474701e74105a73f03a0ac0030b118635518574e1840ab0145ff0172040263560b44c10294bd06a4bb0484ae0044a70194a104649f0100af0027f00009db0f900045b40605608501b2f705e2f903b2fb0972fd0962ff0951b008530301a98703400046c46846645b45244c44a3000560851831a60091a90851af0411ad0405a202c5ab06905c0391ab0371b300898703400046c46846645b45244c44a3001b00560850e31a60395bd0a205801205b01198703400046c46846645244c44a3001b01aa05c0560390de1a80091ad0781af0a31a70e35b10775bd0a205801205d0b72ff18270d1812f709c6e909a3f518041905261108b2fb0716ef09b3fb0e25f30c95ed0c81b105c2fd0e16ff17f2f90a16eb0e046d04346105640b0763f70187610a07550df60309f5ef0212040263560b41b300805b0119870344c10294b50554b30754a308a49f01049d0c77f00009db0f90003011aa0ad05605c17e5a605405c05c45704440301674b0475fb0152040263560b49870344ab00c7f00009db0f90003011b10ad05c0051570301530225560314060175fe01415504f0aa0035470740ad08b0b10133f70186100525eb02a5ef02741809e3f305f15b0366b809d6a702415d00a9330012040264c10294ae00449b00b0af0027f00009db0f90002ab2a21580050600c50090ca2aa00e2a90c42a70c32a50c254317d3f305f2ad00f9330012040260002a215b0360cb69717c54717b00400700302d6a70242aa00e2a905300901f4060175fe0140aa0030b10135eb02a0ad0213f305f2a70732a507255604c5ee0182ad00f0070069330012040264ae00449f01049b00b0af0027f00009db0f90003f72a215903500515503e15302256a03d55602f0020070090b900502715703541a01c4060176120205fe0140aa0030b10135eb02a0ad0213f305f15d00a0070069330012040264c200d4ae00449f01049b00b0af0027f00009db0f90005ef2a215a1580270091ad0651a90de1af0501a70625be03f5bd0dd5aa03305601205d0b72f90dc71617a2ff0636fa1792fb0712f709c0590672fd0db6ef09b6e909a1b10b670c0da7060d930006046907075d17860c17746706f75b17641417560a1746b41734120d83fb0d73f50d66b20d569b0d46950d32aa00e2a717246d04376109961005241817144d06e7411706c216f56816e1ab03745301d7470d25f60d13fe0d054e16d54b16c54516b5f016a2a908e6ba08d2a50cf57309856b03e1540051531693f802754603644b04273f1680090b948406d42204d46e02b41a01c45a02540601777806c61a03c76202e61202074e0235fe0140aa0030b10135eb02a3f305f0ad0211570354300ce6d00b82ad00f15d00a9330012040263560b41b300805b0119870344d806b4ca0284c200d4c10294bd06a4bb0484ae0044a70194a104649f01049b00b0af0027f00009db0f90005ef2a215a15800502706046e02b45a02576202e74e0230570383560b44c200d4ae0047f00009db0f900046846645244c44a3001550ab06001b2f705e2f903b2fb0972fd0962ff0951b006030301a98703400046f46846645b45244c44a3001550560600091a90851af0411ad0405ab0695a202c05c0391ab0371a70949330012040261b300898703400046f46846645b45244c44a3001b01550560601671a80091ad0cd1af0cc2fc01b2f71662fb16559b1646ed1632ff0932f90687070676f306605801230301a1b300805b01198703400046846645244c44a3001b01aa1a605c05603903b2f801b1b00092fd0511ad0651a90642ff0632fb0922f70911af0501ab08f1a706270e0615be03f6fa0905aa03346e02b45a02576202e74e0233560b430301a1b30089870344c200d4ae0047f00009db0f90003000ab05703816205801205d1615a216059b15f0570335ab08f05b01198703400045b45244a1ab03715e2a400e2a908e2ab0242a70326ba08d6a603141a01c4060176120205fe0140aa0030b101356b08c5570225eb02a1520053f305f0ad02115703515504f2ad00f15d00a9330012040264c200d4ae00449f01049b00b0af0027f00009db0f90005ef5462a215a15800503615d6960cb3f615c,
0x10027f00009db0f900061a3011aa0170827170ee05605c30000b1ab01746e02b7620a647605976a05861b04d4230e90ac0030ab02061301c41b03d2a800e2ab0242a70326a602d0020070050742a50cf57309856b03e54604f3f701800901f5ef0272a307955604a4060140b10132ad00f0070069330012040263560b44ca0284c200d0af0027f00009db0f90003f215a15815500b00b1ab0171b101000061a46f3002a915500b1950560120590774610567550df05d05445704474b0475c719447605976a0580ac0030ab03c5b00ed5a70ec0b10133560b405b0119870344ca0284b50554ab00c0af0027f00009db0f900061a1ab01705e2f601b2f903b2fb0972fd0962ff09530301a9870340003001b10100ea5a605405c01205906705703f5bf0641a80091af04b7060932fe0211ad0392fd01746706f46907044d06e44b04244719375b05b75d0a445301d74701e74105a73f03a73b1921a70942f902a45704474b0470ac0030ab03c0b10139330012040263560b41b300805b0119870344ca0284bd06a4bb0484ab00c4a70194a104649f01049b00b0af0027f00009db0f900061a46f3002a91b01aa15500b0030ad01e0ab08174601d77708045202c48307f05c0eb5d205d5a30410b10133560b49870344d60494a70190af0027f00009db0f90004462ff1af04b1912fa01b2f71902f90682ff0936f306670706705801205703f05d02c5bf0655a304030301a05b01198703400046f46846645244c44a3002fc1b01ad1aa1a60390091a90ea1af0411ad0405a60545a202c05c0120570827170dc05906647605945704445301d76a05874b04774701e0ac0030ab02061b04d61301c4230e941b03d0020070050743f70185ef02715905315b03600901f1a70942a307957309856b03e55604a54604f6f20684060140b10130070069330012040263560b41b300805b0119870344ca0284c200d4ab00c4a70190af0027f00009db0f90003002f92a91b01aa15502a18f2fa01b2f718e71608205603946d0437610a005d02147605946706f46907045301d44d06e44b04276a05875b05b75d0a474701e74105a73f03a0ac0030ab03c0b10133560b430301a9870344ca0284c10294bd06a4bb0484a70194a104649f0100af0027f00009db0f900061a3002fe2fc2f81b01aa1a60210030ab0810ad01e77708074601d48307f45202c5d205d5a30411ae0091a90861ad0bb0b10133560b41b30089870344d60494a70190af0027f00009db0f90002fe2fc2f81b01aa1a605d0210030ab0810ad01e77708074601d48307f45202c5d20845a30401ac0091a908605c0120570611af0cc0590e86f618d2f90a16eb18c70f0510b10133560b41b300805b0119870344d60494a70190af0027f00009db0f900046f45644a2fd1b01aa1a601718b55204500800700303d00507456b03e54604f15400515b18a1590aa1570e71a80091ad0cd41a01c6120a676302b46f06170f0512fc01b3010e52ff0632fb0922f709105d0691b11891a70626fa0901af0505aa0330560851ab03745a02574e0a53f70185ef02140301645301d44b0425fb01574701e73f03a0ac0030ab0142f902a5ff01715304b0b101315d00a0070069330012040263560b430301a1b30089870344c200d4ae0044ab00c4a701949f0100af0027f00009db0f900040601400e2ab0602a30e42a70e62a90a92a507e6ab0a86a30a769707d00400700303d41a01c6120a676302b46f06170f0512fc01b3010e52ff0632fb0922f70916fa09005608500904540b07645a0254030163f701860309f74e0a55fb0155ef0210ac0030ab01415907c5ff0172f902a56b08c5530570b10132ad00f0070069330012040263560b430301a9870344c200d4b30754ae0044ab00c49f0100af0027f00009db0f900040615304b1881ac0091a918705d0691af0501a70625aa0331ab03705608545a02545301d44b04274e0a574701e73f03a0ac0030ab0145ff0171b103b0b10132040263560b41b30089870344ae0044a701949f0100af0027f00009db0f90004062f902a0051530e415b08915907b15707a1550792a205f3f202a00904b5ea01315d00a93300120402649b00b7f00009db0f90000b101308530105c1ab03746706f46d,
0x12a307b55c0f555604c55207c1580054060140b10132ad00f0070069330012040263560b41b30089870344c10294b50554ab00c0af0027f00009db0f900030005900a0ad5580ac4080ae1520056000af00800700503115707a0aa0030ad02800302d6a70ef15500b5570192a201715b02a4060140b101315d00a0070069330012040264b00ab0af0027f00009db0f90001580050a92a800e2a507e2a70326a30a769707d2ab0246a60310040070090363f701800302f4030175ef02755701915b02a4060142ad00f0070069330012040260002a215801703015600515302215500b15b02a15d00a93300120402600055715801901b2ff0eb2f90682fd0e12f71b01ae0091ab0ed6f30666ff1af2fb0716ef1ae6f11ad1ad0785b107705801205d02c45301d4511ac44f1ab7470d27451aa7431a95f60d15f41a85f20e23fe0d03fc1a73fa1a645f1a51a90e71a71a454e1a354c1a254a1a17531a015600515308c60207656a08d4610567550b26040b140c19f40a0a86bb08e6ac19e6aa19d2a800e2ab0602a703b2a507e69707d00400700903a41a01c45704400303961202074b0f30570381b10103010170aa0033f70180ad01515500b5ef0275fa01615b02a0b10132ad00f15d00a0070069330012040263560b430301a1b300805b0119870344c200d4b50554b30754ab00c4a70194a519c4a308a0af0027f00009db0f90004032a21580170ec1aa0091af0411ad0405a60545a202c1b30089870340004564521b01a81a605d02c08f5aa0331aa01705601205d0b71b10b64300f12fd0516280f02fb19b2f919a2f719970e19848406d41a01c45a02505902177806c61202074e0230aa0030ad0152ff0f415500b5fa0166f60b015b02a0b10132040263560b405b0119870344d806b4c200d4ae0044ab00c0af0027f00009db0f900040330115801700515703015302255603115500b6a703215b02a40601415d00a9330012040260004032a715800800503b04e5460831560051530ac5590ad4080ae6000af0aa0030ad0153f70185fa01615500b5ef02740203615b02a0b101315d00a9330012040264b00ab4ab00c0af0027f00009db0f900041b2a215800903a00515703015302215500b55602f15b02a40601415d00a9330012040260002a21580ab00303905f3f200b2a307915b02a93300120402600015815500b0185ef0273f60832a307a54704e15600515305715504a55204555701f15b02a40601415d00a9330012040260004021580090360362a308993300120402600015b02a0e845704474b0f35fa0166f60b02040263560b44ab00c7f00009db0f90004033010ab0590210641a80091a70f21b30089870340005bf1b01ae1ac1aa01e0651ac0091af0501a90641a70f21b10b65be03f5aa03348406d4300f146e02b45a02577806c6280f076202e74e0230aa0030ad01e42204d61a0170b10132040263560b41b30089870344d806b4c200d4ae0040af0027f00009db0f90003011aa15a15815405701700515703015302255602f00200700901e2a70326a61970050a76a20a92a80214030162a30285fb01540601415d00a0070069330012040264ab00c7f00009db0f900042330115a1581540ad05701e00700503100904555702255305740301615200500302d5fb01515707a6a70ef40601415d00a0070069330012040264ab00c7f00009db0f90002a315a1581540ad02800515704e1530575460835520450080070050a86aa0e640b07660309f00302d6a70322a602140301615500b3f70185fb0153f305f5ef02740601415d00a0070069330012040264b30754ab00c7f00009db0f90004232a82a215a1580ad02100515703015302255602f00200700502115500b3f305f00901e40601415d00a0070069330012040260004233f62a82a62a215a15802107e2a400e69707d2ab0602ad00f9330012040260003f62a82a62a21580050210030ab0af0ad0156010ae5fa0164090ad4020455580ac55305715200515704e5460833f701815504a5ef02755701f4060140b101315d00a9330012040264b00ab4ab00c0af0027f00009db0f90002a62a215a15800901e0827170ee47605905605c42319676a0580ac0030ab03c0b10132040263560b44ca0280af,
0x101e1ad0781ab0371af0a35be03f4531ba5b11b944b1b85bd0dd05601205d0b72fd0db2ff0f42fb0712f90a12f709c70c0da7060d97001b70590216f60b01b10b66f31b66ef09b6eb0e06e909a30000846105646d04348406d46e02b45a0257550b276109977806c76202e74e0230aa0030ad0156100526040b15fa01641809e4120d840c0f64300ce4020b33ff1b53fb0d73f50d600400700302d6b809d6b20d56a702469f1b469b0d46950d32aa00e2a905300901f3f70352a70732a50722a307b55c0f555604c55207c54f1b354b1b25451b11580054060140b10136d00b82ad00f0070069330012040263560b405b0119870344d806b4c200d4c10294b50554ae0044ab00c0af0027f00009db0f90000000091af05d1ad0845d307f1a90aa1a70f805c01205900a1ab0f70570381b10104820807760810aa0030ad0155fa0164020b300400700302d6a70242aa00e2a905300901f2a70732a50722a307b55604c55207c1580054060140b10132ad00f0070069330012040263560b41b300805b0119870344d60494ab00c0af0027f00009db0f90003000080775b00781ac0091af0a35bd0a21a70f81a90aa1ab0f71b101046105646d0437550b27610990aa0030ad0156100526040b15fa01641809e40c0f64020b300400700302d6b809d6a70242aa00e2a905300901f2a70732a5072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293970944 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293970944) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293970944 12 c_Sw_m5s3_4293970944 (by decide +kernel)

theorem lb_m5s3_4293970944 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293970944 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293970944 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293970944

def f_2 (x : Fin 5 → Bool) : Bool := (4210083840 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4210083840

def f_3 (x : Fin 5 → Bool) : Bool := (4293969920 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4293969920

def f_1 (x : Fin 6 → Bool) : Bool := (18441957903632957440 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4293967872 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4293967872

def f_6 (x : Fin 5 → Bool) : Bool := (4293970944 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4293970944

def f_4 (x : Fin 6 → Bool) : Bool := (18446742978237038592 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282346559299488389995181624260558848 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101768__k8

theorem PEqualNP.Outside.V_meta_101768__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559299488389995181624260558848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559299488389995181624260558848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101768__k8.upper, PEqualNP.Outside.V_meta_101768__k8.lower_0⟩
