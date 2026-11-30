import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101114__k8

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

def f_m5s3_4005560320 (x : Fin 5 → Bool) : Bool := (4005560320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4005560320 : List ℕ := [0x1000006f800474d00000000000000000000000000728005fc00000000000000000000000000000000720005f8000000000000000005f4000000000000001c71cc00001c6000000000000000000000000000000000000000000000000003a00084400000000000000000000000000000000000000000000000000007f80000000000000000000000000001ec53000001480025c003580000000884000000000000510000013e000003bc00000000000050c000000000000398d5350d34fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000021200000001f700000000000000000000000000000000000000000000087800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d80000000000000000000000000000000000000000000000000000000000000000000000000000009d9278c000000000000000000000000000000000000000000001cd0000000000000007ac000004800000400ff000000000051c004cc0000000000000000047c000000000000000007a8000a0220a8fe000003f400000000c80023000000000000000000538000000000000000000000017800378000000000000000003b40000000000000000000000518004c80000000000000007f1d8510a43f0f83d0f000000000000000000000000000000000000000000000000000000000000000000000000000000000006f40000000000000000000000000000000000000000000000033800000000000000000000004ac0000170000005b400000000000000000000000000000000000000000000000000000000024c00000005bd6e00000000006cc000000000000000000000045c0000000000000000000000000000000000000000000000044800000000000000000000002ec00000000000000000000aa1f177000f93dcf43c400000007bc00000000000000000000000000000000000000000000000000000000021c0000000000000000000000000000000000000000000000073c007d400000445e4ac0b80000000000b3000000000000000000000000073800200005d97b1184d5e800000004b4002c0002c80000000000000000000000000003800000085000000000000000000000000000000000000000036c00001f6130721c4701600000000000000000000000000000000000000000000000062400000000000000000621b96ac00000000000000000000000000000000001b8000000000000000001b70000042c00000007780000000000000000000000000000000000000000006a99d0000000000000006a4000000000000774006a000000000000000000000000000000000770000019c000000000076c000000042800000ea2d0cb320c3224000000000000000000000000000000000000000000000000011c4f000000000000000000000000000000000000005407a17c4f1e4000020000000000000000000000000000cc3b0781708c0000000490001e000000005340000000000000013d31400544000021b00000000000000000000001f20000023c00000000000000000000000000000000000000000000000000006d00000000000000000000000000000011a0000000000000007e0000000000000000000000000000000000000084cc600000000000000069000000004600068c0000000000000000000000000c1668000000000000238000000086a19000a70b4190300f01c0306c08,
0x10000000000740007980010c000012a001ed000dd0d800000000009422caf0000000000000000000000000000000000000000310860000000000000000000000000000000000000000370000000066074000002c4a94040019400000000000000000000000000000000000000000000000628000000000000000000018b00000001140000000000000000000000000000000000000000529ba000000000000000000002dc0000000000000000000000001827880000000000000000000000000000000052d0f000000000000000000006b40000000000000000072dac00183784000000000000000000000000000000007259e0018478000000000000043000619df0005c5747575800001854dc000000000000000000000000000000000000000000000000000000000000000000000000000003a4ca7f000000000000000000000000000000000000000000000000000490000000000500000003a00000000007fe020000000000000000000000000000000c49f0020f48ce77c07d0940000000000961dd4200000000000000000214880000000000000000e5249fa000000000000000000003b8000000000000001450000000000000c00012239000001f118000000000000000000000000000000000000000000000000000000000000000000000000000000001b500000000000000000000000000000000000000008411b00000000000000000000001f9000000000000000000000000000000000000000000000000000000000000000c7874000000000000000006980000000001a500000001190000000000000000000000000000000019b00000000c200000000000000000000240000000000218578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd8e64c00000000000000000000000000000000000000000000129000000000000000000000001600000000005ad690000016c0000000000000000000000745e5001c40000000000000000001400000000a43d4f259800080000000000000000000000000000000000000000000000000bc00000000000000000000000000000000000000000000000190000000000000000000000007594000001006e1b46b19800000000000000000000000000000000000000000000000000006340000000000005a800594002d400000006b8000000063c00000000000000000000000000033000000000016c00168000002e400000004340000000000000010400000000a200000590000000000000000000000000000244000000067c0000000000006bc00000000000000000000004550500000000002096758c000000000000000000000000000441060000000000000a1588002e107000000000000000420001385a5e000001900000000000000005d5745cd725c400000000000000000000000000000000000000000038c8d22949854000000000000000000000000000001e80000075400000000013a000004c1d700000000006040000000000000012070000000000000000138001d400000760004ec002b400000004b80000000000000000000000384005f000000000000000000000000000000000000000000000000000004e40040c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fcd10000000000000000000000000000000000060000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f1b1688be00000000000000000000000000000000000000000000000000000000000000000001b0684bd00000000000000000000000000000000000000000000000000000000000000000001a02f000000000000000000000000000000000000000000000000000000000000000000002fc0000000000000000000000000000000000000000000000000000000000000000000220d27cc00000ab158691a0671b00000055709c3704000000080400001fd65400000000000000000000000e19665cf83d8f33c00000000000000000000000000000000000000000000000000000000000000000000000340d4982649a37d994c605812030020e8220c8360782e0682a09000000000000000254621504a184da364d849a1f5040087000484fb3e8fc015257d15912ca602c02000005602c0381a0000056c180280d001da570010013400000000000000000000000000000008400000000000000000000000000035c0000000000000240000000000590000000000000cf000000015701000000000001500000000000014c00000000000980000000000003ac00000000006300000000000180000156000000000000000000000000000000000a00000000000001b600000000000000000000000001a80000000000830000000000000000015500000000000000015c0000000001a7000000000044c000015400000000000010e0000054cb6000005481257d60585350000000000000000000000000000000000000000000000000000000000000000000191000000009e0e400000000000000000000000000000000000000000000128731e900000858000000004c2b000000000042400270000011e00000000000000079000040000021700000000110700000000000ae274300000000000000000014f000000000000000001027ec47000000000000000000ec000000000000000001270009b000000001f000001087e090000000000000000000000000000000000000000000000000000000000000a300000000000000000000000006ec000000000000000000000000000000000000029400334000000000000000002a1d20000000000000000000000000000000000000000000000000000000000000008432400000000000000000001b20000000000000000000045800000000000000000000000000000000000000000044400000000000000000000ba0000000041568002046f714000000000000001d97b0000000000000000000000000000000000000000000000000000063000000001740038800000000000000000000000000000000001d300000001e70005000000520007b8004bc4500000000000012c61c0000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4005560320 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s3_4005560320

def c_Sw_m5s3_4005560320 : List ℕ := [0x177203676401f74c0b873c0b773b05975a01c47e05c47008a4580b644810b44707446603f1b103471e0896e70725c00b15a810a59810959708835605598704a4d30204c60034c50144bb00549d0b520900a0af0017f00009db1510002ff1a705906719805d1971ae00e46603f1b10341ad0711ab0701a906f1a70573560551b300d98704a0005b72ff0660a63531963510f735519534f0f534d0f234b0ef20619498704a3590a59db15100035605503f75b1930004663572ff03f1923540aa42a19120400b1ff0672030552010681fd0662070871fb06b6221900b000235118f34b18e0ad0a277318d73a04d7520b475418c47f18b44605b45e18a4601890ab01034f0f434d0f15ce0865b11885af1875970b305c01a7670131ae00e0571004730f91ad0711ab0701a906f1a70570590b05b60fc1b103470610246701c35303f1b300d05b01998704a4d30204c60034b509f20900a0af0017f00009db15100075a3572ff03f1865c60b21ac00e1a70b15c10ae47705a47101f76b1087650ad0ac0020ab0107670134730351ab0451a904c5c30fc0b10fa34b10773d10644918573b05944718434d0a073f10544b18334f08174310444f1823510a174b1034571817161806f717f6ef17e6eb17d6e917c05601a05d0730590b046701c35303f1b10347100ac7061026e70721af04b1b300d05b01998704a4cb0584c60034c50140af0017f00009db15100075a5b63572ff0fc17b70d0855bc0841a800e1ab0af5c10ae47101f46d02e7650ad7611010ac0020ab01276d0154790441ad0431a702d5c90fb1b10347100ac1b300d98704a4cc0084c50144c10250af0017f00009db1510005c33572ff1ae0b00570fc17a1ac00e1a71791ab1781a90ab1b300d98704a0005c95c31b01ae0fb1773f21763540aa20400b2070a91ff0672030552010681fd0661fb06b5ea04049b01120900a7f00009db15100073a44635235034e34c34a0b10fa1755c304205c01a1ae00e0571000590a81ad0711ab0701a906f1a70571b300d05b01998704a0007075b74734661b00f91742fe02c2fd1732fb1722f91712f717030302b98704a0007243000f80fd61601b0aa0020ad0a75fc16f4c60034ad0820af0017f00009db1510002010b00f60ff61c02a0aa0020ad0835f616e4cc0084a70560af0017f00009db1510001ff0b00f30fe61c02a0aa0020ad0835f616d4cc0084a70560af0017f00009db1510001fd0b00f00fc61601b0aa0020ad0a75fc16c4c60034ad0820af0017f00009db1510001fb0b00a300b2030281ff0ff1fd0fe2010fd1fb0fc60b02361c02a61601b0aa0020ad04175a03f3520a63550fb0b10405eb0f03510a334f15434d15334b1523570fa2070f920500493204a4cc0084c60034bb00549b0113590a520900a0af0017f00009db15100098704a0020b100f0ab02361602960a02820200b2010f81ff0f61fd0f31fb0f075a03f3520a63550fb2050043510a334f15434d15334b1523570fa2070f993204a0ad06e4c60034bb00549b0113590a520900a0af0017f00009db1510009875eb0f000b2010f81ff0672030551fd0661fb06b5ea0400b00020ab0107670a30ad0a474e16b20500435303f34f15434d15334b15293204a2070f775b06d4c60034af06949b01120900a0af0017f00009db1510009873510a300b1ff0f62010682030551fd0661fb06b5ea0400b00020ab01276d16a0ad0a27541692050043510a335303f34d15334b15293204a2070f57660f475b06c4cc0084b509f49b01120900a0af0017f00009db15100098734f15400b1fd0f32010682030551ff0671fb06b5ea0400b00020ab01276d1680ad0a474e16734f0817431662050043510a335303f34b15293204a2070f27660f175b06a4cc0084af06949b01120900a0af0017f00009db15100098734d15300b1fb0f02010682030551ff0671fd0665ea0400b00020ab0107671650ad0a27541643510a174b16334f08174316234d0a073f16120500435303f93204a2070ef75b0654c60034b509f49b01120900a0af0017f00009db15100098734b1521607ed15f7ef15e3f215d44615c00615b05a15a7f101149a15993204a9861580ae1577f31567eb1557e91547e71537e51527e31510009db151,
0x135605549f10d7f00009db1510003f73012050ab05906a0182a50492a90612a306015a0061550c01571232ab0962a70d55470c156d0766bd0950040070030672ad01715d00900700c00903015903a15302200093256f42742541f41c3f60670182a50492a70532ab09415a0062a90522a305115705e15504e2ad01715d00900903015903a1530226be07c57403900093256f42742541f3f60030671c630002c2f91c56e60743f307b5eb1c444605935605530302b98704a49b0117f00009db15100073b5962fe2fc2fa2f62050ab0590591c342111e3540aa61911d4c80ce7f00009db1510007692050b10650182ab07a2a90d42a70d32a50d26bf1226b212100400700305f2a312056308e15200615b0bd1590bc1570bb1550be30111f2ad01715d00900700c41f02742111e4120500090d193300420400b20302920103e1ff03d1fd03c1fb03b20708761700f61911d60a01e0b00020ab01276d01547904f5c802d1a600e1ab1c21ad1c11a91c005c01a0590651b10347141bf2fd0d06fb1be2fb11c2f90cf6f31bd0ad04175a01c1af04b46603f5b70663560551b300d05b01998704a4cc0084c80ce4c60034bb00520900a0af0017f00009db1510002ff0560340061590791530785750480080070050a500302415701d15501656f0a240b1bc15b1bb6031ba30108c7520b415d00900700c4070cd42404741e02141d03142b02693300420400b20302862303861502f5ff0cc60b02361c02a61601b0aa0022070372010f61ff0f31fd0f01fb0a30b10fa45e11374e0cb45a1b935310c5ae1b85aa1b774c0b84580b65a81b635106d34f06c34d06a34b06573b0594470745970ca1ac00e1a906b1a70671ab09f77203647e05c71e08976401f4700937100ac6e70720ad04175a01c1af04b46603f5b70661b10343560551b300d98704a4d30204cc0084c60034c50144bb0054b31b54af06920900a0af0017f00009db1510002ff05906500615911b15307757b0c956d07600042a41c15c15a1561540050a500700303900511a57504e5561191540061570a200903015903a15302200056f42541f40a40615c15a0060a21b455a1b300400700303957505e00042540a1570080060a200700303900511857505e54a1171560061550a200903015302256e09f3fd1b25f51b115b1b01591af7441ae30108c15d00900700c42404741e0213fb1163ff09242b02693300420400b2030286230385f70c85f311560b02361c02a61601b0aa0022070372010f61ff0f31fd0f01fb0a30b10fa3531ad74609045210e4501ac74211444e1ab7520b445e1135ae1aa5a21a95a01a859e1a70ad04135106d34f06c34d06a34b06577203673b05975a01c47e05c44707446603f1b103471e0896e70725970c735605598704a4d30204cc0084c60034bb0054a70564a51a64a311220900a0af0017f00009db1510002ff1ab05909f0070030390050c657504e54e0c50004253fe1550080060a21a50040070091a454c1a354b1a215200600302415701d15501600056e41f3fc3fa15c15a15800609f0070050910090bf5680c456308e15200600302415501656f06b15b1a11591a015719f30108c15d00900700c41905d41307542404741e0213f711142b02693300420400b2030286230386110465ef11060b02361c02a61601b0aa0022070372010f61ff0f31fd0f01fb0a30b10fa35319e73e10f44a19d74609045210e5a219c59a19b0ad04135106d34f06c34d06a34b06577203676002e73b05975a01c47e05c46c0c344707446603f1b103471e0896e70725bc0845970c235605598704a4d30204cc0084c60034c10254bb00549f10d20900a0af0017f00009db1510002ff1a905906b0070030390050c157504e5460c015400600903015302200056f42541f3f615c15a15815600606b19a54719900800700508f54408d15200600302415501600056e41f3f63f415c15a1581560060680070030240090bf00508f56f02256308e54408d1520061550be15b0bd1590bc1570bb30108c15d00900700c41307541e0213f50ba42b02693300420400b20308b6230385ed0b960b02361502f61601b0aa0022070372010f61ff0f31fd0f01fb0a30b10fa35310c0ad04135106d34f06c34d06a34b065,
0x161700f60a01e0b00670ab01276d0154790444670645c90ab5b706f3560554cc0084c60034bb00520900a7f00009db1510004462041a905707400b20302920707e20103e1ff03d1fd03c1fb03b61700f60a01e0b00670ab0107670134730355c30fb1b103305d07346706430006c1af0405c802d5b705735605598704a4c60034bb00520900a7f00009db1510004462041a705707202860b07d20200b0ac0022070372010f61ff0f31fd0f01fb0a33560554bb00520900a0af0017f00009db1510002040b00aa0670182a90612a306015a0062a513d15513c2a70d515713b2ab0e56b90e45690916bd09557b0c96b30e30040070030743f606700903015903a15302256e0724261e742011f71a1e67141e547a1284741e441d13a7110ae42413971812e4131387070f976e1277681e342b0e271f0e147f0367730386221e24190e041e13770d0857120dc47101f46d02e46701c47801547201376502f76104675b02376c0127660100aa0020ad07d61408b6100dd60a02820200b2070372010f61ff0f31fd0f01fb0a30b10403510a134f08134d0a034b10774b10374310473f10573d1064571e144f1e044b1df4491de2ad01715d00900700c9331245c012c5a71dd59f1dc59b1db5991da1b103305d0542ff06630006c5ce0865bc0df5b604b35605598704a4d30204ce0d64cc0084c80ce4c60034c50144c10254bb00520900a0af0017f00009db1510004462041af0570400182a90612a70532a50492ab0942a30602ad0179331d915a00600904815705e15504e5740390004253f715c1581520030740061590791530785750480080070050a515d00900700c00302415b03215701d15501600093256e42a42542141f41c0720a95ea04020600b20302920103e1ff03d1fd03c1fb03b61700f60a01e4c60034bb00549b01120900a7f00009db15100044635034e34c34a2040b10400b31ae00e1ad0ca1ab0c71a90c21a70881b300d98704a0005971b006d0972fc02c2f70de2f90992fb0981b000e2ff0661af0b31ad0ca1ab0c71a90c21a70885b606459613605601a0591d848513546607e4460a905d08720600b20302920103e1ff03d1fd03c1fb03b61700f62913460a01e5ea0400b006c7240f830302b1b300d05b01998704a4d81334c60034bb00549b01120900a7f00009db15100030020406c02c2f70de2f90992fb0982fd0971b000e1ad0431a702d1ab0451a904c5c904f5c30421af05405c01a0590650570682ff03f47705a47101f46d02e46906346701c47801547201376b09b76502f76104675d09a75b02376c0127660100aa0020ad07d61a13261408b6100dd60c13160a02820200b2070372010f61ff0f31fd0f01fb0a335605530302b1b300d05b01998704a4cc0084cb0584c60034c50144c10254bd0624bb00520900a0af0017f00009db1510003002040b006c0fb1b10971af1302fc02c2f71d72f91d62fb12f5c20357120dc5c804471812e30302b98704a0004794733002fe05706802c2f90992fb0982fd0971b000e2f712d1a70da1a90841af12c1ab0af1ad0b27110935b90db5bd0c35c108a5c712b30302b1b300d98704a00047647046c4683002fe05906500700904800302400508f57407856f02254408d15200615b0bd1590bc1570bb1550be3010686e71d544704d73b0592fb1d42fd1d371a1d240512a5fd1d171212941d0313f50ba47a12842404747201341e02161502f5ed0b976e12761c02a76601061601b0aa0020b106574c0b87681d04580b673c0b744810b4741cf5cb1ce5c41cd76401f47008a5c00b15a810a5981090ad12675c0635c30fb15d00900700c4680db1af04b9330045c802d5b80da5b70575970883560554ce0d64cc0084c60034c50144bd0624ad08249d0b50af0017f00009db1510002fe2f62051b01a70590590962aa0186bd0952a90d90040070090482a70d82a50d72a312557407915806800302415b03215701d56f0674261cc61e1cb42404741e0212ad01715d00900700c61c02a61601b3f706a9331244ce0d64cc0084c60037f00009db1510006e641c4043f43012050ab05906811444e1ca7431156ee1c95f21163560554a31127f00009db1510003fb3012050ab05906b10f44a1c873f1106ea1c75ee111,
0x10b50af0017f00009db15100056e2ab1530291387070b030006500047647046c4684664132fe05903700e1ad0431a702d5c904f47801576c0120aa0020ad08073a04d44605b59706d0b100f1b107f1ab0451a904c6160275c30421af05420400a3560551b300d98704a4cc0084c600349b0110af0017f00009db15100047344841f2fe05d02911b57b1fb15800615307756d14142b02641d03162309d61509c0ac0020b101e60b05041305f6ca0e76bc0962aa0180020072a302800909e2a503700500b2a90292a703d0ab01b56303c15b03215701d1550166170212ad01715d00900700c93300420400a4d30204c60034c50144bb0050af0017f00009db15100056e41e00b0d56bd14141d03161509c0ac0020b101e60b05041305f56c0770020070ab01b15200600909e56303c15701d15501600500b61702115b0531590d815d00900700c93300420400a4c60034c50144bb0050af0017f00009db15100056e41e2a703d1fa61005d4181f96b813d0ac0020b101e60b05041305f5680c40020070ab01b15200600909e56303c15501600500b61702115b0491590d715714015d00900700c93300420400a4c60034c10254bb0050af0017f00009db15100056e41e2a503712a4041f85fd0a75541f76a41f60ac0020b101e60b05015200641305f1590d90020070ab01b00909e56303c15701d15501600500b61702115b06115d00900700c93300420400a4c60034bb0054ad0820af0017f00009db15100056e41e2a902912515800615312015701d15501615b06015d00993300420400a00056e2a30080280a542b02641d03162309d61509c0ac0020b101e60b0504131216b300b6bf1220ab01b56303c15b03215701d15501661702115d00993300420400a4d30204c60034c50144bb0050af0017f00009db15100056e41e00500b0d42a80182a70d32a50d22a313e2ab07a2ad01793300420400a0006be6b300b0541ae00e2ff0341ad0431a702d0570351ab0451a904c5c904f5c304247801547201376c0127660100aa0020ad08073a04d44605b05c0400b102959706d1b100a3560551b300d98704a4cc0084c600349b0110af0017f00009db15100020400a00615907915307857513f00400700305f56303c15b03215701d15501656f03b4121f55b607346701c75b02360a0284251f420200b41f07f5c904f5c304247801547201376c0127660100aa0672070372010f61ff0f31fd0f01fb0a315d00900700c9331f30091f20b102905c0403560554cc0084c60034bb00520900a7f00009db1510002041b100a1f115800615308e15b03215701d15501600056e56315c03c0182a90d42a70d32a50d22a313e6b21f02ab07a6bf1ef0020072ad01700700c0050e600093256f41e41300803b02920200b20103e1ff03d1fd03c1fb03b20708705c04061700f60a01e4c60034bb00520900a7f00009db1510002040b10291ee1ae00e1ad0431a702d5c91ed1ab0451a904c5c31ec5d51eb4791ea05801a0570404731e948513561d1e86291341b103330006c20600b20302920103e1ff03d1fd03c1fb03b61700f60a01e0b00721b300d05b01998704a4d81334cc0084c60034bb00520900a7f00009db15100020405c0400b21ac00e1ab0af1a90841a70da5c712b5c108a5bd0c35b90db47705a76b09b61a13247101f76502f61408b46d02e7610466100dd46906375d09a60c1311af04b5b70a846701c05801a75b02305704060a0281b103320200b30006c0aa0672070372010f61ff0f31fd0f01fb0a33560551b300d05b01998704a4cb0584c50144c10254bd0624bb00520900a7f00009db1510002040b005c07207e20600b20302920103e1ff03d1fd03c1fb03b61700f60a01e0b00670ab0107670134730355c30fb4670645c80435b70711ac00e1af0401a70721a90741ab08144713659706d3560551b300d98704a4c60034bb00520900a7f00009db1510002041b005704000b20302920707e20103e1ff03d1fd03c1fb03b61700f60a01e0b00670ab01276d0154790445c90fb1b103305d07346706430006c1af0405c20455b707035605598704a4cc0084c60034bb00520900a7f00009db1510004462041ab05708100b20302920707e20103e1ff03d1fd03c1fb03b,
0x113c5561195460c04530904780154720137470c876c0127660100aa0020ad0830b100f5f609261602705d0293fe0c641e0e654e0c556e00b2ff02d20400a35605530302b05b01998704a4cc0084c60034af0694a70560af0017f00009db15100015500500d0df5bd08546d02e7610461ae0fb5c20355c804470c0e061005d05601a05906a47801547201376c0127660101b103320400a35605505b01998704a4cc0084c60034c10257f00009db1510004193f73010ab05c00d0d92a80182a70d82a50d72a302815800615300b0090372ab02315b03215701d1550162ad01715d00993300420400a00056e00b0df1ae0fb5bd0855c20355c804405601a05909371013a70c0e01b103330000d47101f46d02e76502f76104661403161005d41c07641809100400700302447801547201376c0127660100aa0020ad00e0b100f61602705d02941e00b56c0775680c40090372ff02d00700c93300420400a35605505b01998704a4cc0084c60034c50144c10250af0017f00009db15100056e15300b07915800615307857504842404761c02a0aa0020ad00e15b03215701d1550160b10d115d00993300420400a4cc0080af0017f00009db15100056e0090370bf0080070050a541307556303c42b02662309d41d03161509c60b07d00302441e00b15b03215701d15501615d00900700c93300420400a4d30204c50144bb0057f00009db15100056e0ad00e2112a40182a72106a720f6cb0e84070cd42b0265ff0cc6230380aa0020ad0a477203674e0cb47e05c45a14971e1486fa0d02fc0372fb00d2a90522a30516be20e0b100f2f703e05801a61602705d0292ab02341e00b1af0340570682ff02d2ad01793300420400a35605505b01998704a4d30204c60034af0690af0017f00009db15100056e47947330000500d00e1a70591a90ab1b10981ad20d1ab20c5c814771912f2f703e2ff02d20400a1b300d98704a0004792fb1ae05c05900d0de1b000e1ad20b1ab20a1a92091a72081b300d98704a0002f71ae05c03e00e1a70591b10991ad2071ab2061a92051af0342f802c2ff02d20400a30302b1b300d98704a0003002fc2fa2f605c0590371302fc02c2fb2042f92032f72022ff02d30302b98704a0003001af03406446603f5b70660560343560550002ff02d0431ac00e1a702d1b107f1ab0451a904c5c904f5c304247801547201376c0127660100aa0020ad04175a01c4660735b70291af0540b100f61602720400a3560551b300d98704a4cc0084c60034bb0050af0017f00009db15100041f2fe05d02905b5970e944704d3f307b73b0805eb06e0ac0020ab0107670134730425c207f1b000e1ad0711ab0701a906f1a70570b100f1af05461602720400a3560551b300d98704a4c600349b0110af0017f00009db1510005b741f2fe05d02900e1ad0431a702d1b107f1ab0451a904c5c904f5c30421af05405c03d05903746906375d09a47705a76b09b60c1452ff03f46701c75b02361a14647101f76502f61403141c09546d02e76104661005d4180e441414460a0754120e342220147f03647801547201377303876c0127660100aa0020ad09d62202642a0e80040070092005721ff1580061530296ca0e72a90526be07a6bc0966b81436b41426b20e50b100f61602700302441e00b15b03215701d15501615d00900700c93300420400a3560551b300d98704a4d30204cc0084cb0584c60034c50144c10254bd0624bb0050af0017f00009db15100056e2ab0230e15ce08671e0e21ae0fb1b10335c80443000685c203505601a05b01998704a00047e47947342b2fe05c05803d0861ae0fb5cf0e11b103371e0e25c20353000685c804405601a05d0294490b773d0b95ec0ba05903747705a76b09b61a1464221fe3f408f6c21fd2ff03f46d02e46906347101f46701c47f03647801547201376104675d09a76502f75b02377303876c0127660100aa0020ad07d61005d60c14561403162202660a0754180e441414441c07642a0e84120e30040070091fc54408d0b100f6160272a305100302441e00b6ca0e76be07a6b81436b41426b20e556c07700700c93300420400a35605505b01998704a4d30204cc0084cb0584c60034c50144c10254bd0624bb00549d,
0x12202aa0186bb21f2a721e2a514056a14c15600615500815b0052a90522a30516be07c00200700903041e00341b14d61314e0ac0020b100f0ab00e00500d15903a15302256e00b2ad01715d00900700c93300420400a4c314b0af0017f00009db1510000000ee2aa0182a721d6b70ed69f21c2a521b56621a54e0c52a90522a30516be07c00200700903041e0034170ec3ff09260f0eb5f70830ac0020b100f0ab00e00500d56e00b2ad01700700c93300420400a4bf0ea4a70560af0017f00009db1510001550080532a60182a50492ab0ee6b70ed5661502a90522a30516be07c00200700903041e0034170ec60f0eb0ac0020b100f0ab00e00500d56e00b2ad01700700c93300420400a4bf0ea0af0017f00009db15100015b00500842400300800700300500500d00700c93300420400a00041e00321915600615521815b14f5422175750483f307b5eb06e0ac0020b100f0ab00e15903a15302256e00b15d00993300420400a49b0110af0017f00009db1510004250090080612a80182a30602ab0ee6b70ed2a70532a504956615015a00615705e15504e5740394240034170ec60f0eb0ac0020b100f0ab00e15903a15302256e00b2ad01715d00993300420400a4bf0ea0af0017f00009db15100041e0030050fb1af04b5c81475c21295b70a805801a0570dc1b103371913971313730001047201347801576621676c21561702161d04705d05b59701246701c44704d75b04173b0800ac0020b100f0ab00e20400a35605505b01998704a4cc0084c60034bb00549b0110af0017f00009db15100042441e00306d1b10e93f307b5eb06e0ac0020b100f0ab00e20400a49b0110af0017f00009db15100059701206d1b10e959605b05c01a05706805906547705a47101f46d02e46906344704d3f307b76b1087650ad76110175d12673b0805eb06e0ac0020b100f0ab00e2ff02d20400a35605505b01998704a4cb0584c50144c10254bd06249b0110af0017f00009db15100047947330001003b41f02741205061700f0090d160a01e56e00b93300420400a4c60034bb0057f00009db1510000b100f0942aa0182a70532a504915a00615705e15504e57403942404761c02a2a90522a30516be07c00200700903041e02161601b00500d15903a15302256e00b2ad01715d00900700c93300420400a4cc0084c60037f00009db1510000ab00e13f4250480080942aa0182a90612a70532a50492a306057414f15a00615500d15700e15903a15302256e00b2ad01715d00993300420400a00000500d02c2f90cf2f712d2fd1482fb2146f314a71109371f05c30106b05803d47f03677303847101f76502f4530906220266140317470c847801576c01247201376601005d02942a0c941c0765f60923fe0c63fa1180aa0020ad14e61214d41a2130b100f61602741e0e657a13b56c12354e21254a11756a14c56e00b2ff02d20400a35605530302b98704a4d30204cc0084c60034c50144c314b4a70560af0017f00009db15100015700500e0d06fb1492fc02c2f703e45b0cb2fb11c1af03474f0cc2f90cf6f314a05801a05706830100d5fe0cd41809140611a3f60c1568]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4005560320 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4005560320) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4005560320 12 c_Sw_m5s3_4005560320 (by decide +kernel)

theorem lb_m5s3_4005560320 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4005560320 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4005560320 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4005560320

def f_m5s3_4273995776 (x : Fin 5 → Bool) : Bool := (4273995776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4273995776 : List ℕ := [0x1870004261d4a400000000000000000000000000000000000000000000000000000000000000000004bc0000147000000000000000000000000000000000001b0000000000000000000000000000000000000000000000000000000000000000015b000000000000000000000000057000000000000087c0000000358d50000000000000000000000000398768e0000000076800764007600089c0000000000000000000000000008940000000000008dc00000000000059c0000000000000000000000000000000000000000000000000000000000022a0000000000000000000000000002390000000000001720000000000001600000000000000000000000000000008900000000000005b400000000000000000000000000000236000000000000000000000000000000000000000000000000004d0000000000000000000000000000000000000000000000000000000000000000000000000000000015700000000000000000000000000000000000000007fc00000790000000000000000000000028000003f8fd000000020011c0052c00000000000000000750000000000000000007a0001240f000fc000003ec000000013c0079c00000000000000000595ab52800000000000000000000000000000000000000000088400500000000000000000008cc000000000000000000013e0f4a00a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c0000000000000000000000000000000000000000000000024800000000000000000000005c000000000000000000000003600000190000000000000000000000000000000000000000014896000000000000000000001cc000000000000000000000047c000000063c00000000000014400000000018e63400001fe30400000000000000000000002dc00000000000000000001057e0670d8310c02f0b800000000004a000004b00000000000000000000000000000000000000000000000000000000007ac000000000000000000000000000001de000007a800504000000064c6800000000002750d5180000000000007b217001f47a4001e8002acac0cc4e1a400000004d800001f02bc00000001bc00420000000000000000000000000000000004d4000010700000000000000000000000000014f1ac662a84d15c0000000000000000000000000000000000000000000000000000000000000000000001c600000000000000000000000000000000000001c5001f30000000000001c40000044c00000000000086800000000000000000000000000000000000003145d000000000000000468000000000000000006e800000000000000000001184c000000000000000117000000000000000000004480000000439c36e5b244400000000000000000000000000000000000000000000000000000000055400000000000000000000000000055000898db1d05028c00001250000000000000000000084c0010c530f82c094000000076c007080000000374000000000000000000000000000001480000000000000008c40000093384e01c400000000000000000000000000000000000000000000000000004840000000000000000000000001f200122000000022c000008c000001d50000000000000000000000000000003508f00000000004800030c0000000000006dc0057931000002380000000000882f00000000000002e8005a52e5ad6a8bcfa078180201302c0305806,
0x186000000003380083800085cf001dd0009e001440ec00000007c48c2cd0c000006900000000001382b400000000000000000000000000000000000000013741800000000000000000000000000044038000002b9034100017c00000000000000000000000000000000000000000000000000000000000000674000000000000001c70019b0000000000000000000000000000000000000126000000000000000000002c800000000021b00000000000000000000000000000000000000002500000000000907e59a00000000000000046c00000000000000000001bc0000000000000000000022c0000000000000000077119002040000000000000004500000000001a35f883000000019c80c0000000000000000000000000000000000000000000000000000000000000000000000000015800000000000000000000000000000000000000000015a00000000000014900000878008480000035000000000027dc18b400000000000000000854000000009c0000159864df5b8c90980000000001d7490000000000000000000014d8a000000000000000000000000000000000000000020888c0000000000000000000235000000008700000598000000054000000000000000000000000000000000000000000000000000000000000000000000000000000001c08ac0000000000000000000000000000000000000001238e80000000000000000000171000000000000000585d600000000000000000000000000000000000000000005b888000000000000000003116c00000001b800000000000000000000268000000030a3400000000bd0000000089000000000000000000002ec0000000000545fc00000000000012c00000400000000000000000000000000000000000000000000000000000000000000000000000001e2000000000000000000000000000000000000000000000001e10000000000000000000000022000000000062588000000d000000000000000000000002720d851d30000000000000007441a001d0000a73c8ee618000f1ef000000000000000000001a9a66b00000000001ee0000000000000000000000000000002080000000001ed3c5870000000000000000000000000000000e90f7d4001f4862148418000000000000000000000000000000000000000000000000000000019f000000000000000680007219e00000000ed0000061400000000000000000000000000049c00000000000000000000002d400000004558a0000000000590000000000000000000000000000000000000000000000001186d25c0000000294a46100047000000006ec0000000000006f800000000000000000000002340000000000000000060c002f800000006cc0000000000002d000000000000000000000006946e64800001a80000069c000000000000000000000000000000000000000000000000000000000000000000000000001e60000000000000000000000000000000000079400000000020c0000034e0b0000026c0042d3d81e06814000020f0000000000000000014572ccd000004ac004f0701652a00000000005300065400000000000000000000000000000000840006500000000000000000000000000000000085800428000000000000000000000000000000000000000000000000000000000664000000000000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000729bd6d1b1000000000000000000000000000000000000000000000000000000000000000000011e6d91600000000000000000000000000000000000000000000000000000000000000000001b52e400000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000001687c5380000032298621846319000001ce321cc001cd0000000000000006b40000000000000000000000091af6b8f63d0f03ac000000000000000003d4f33bc000000000000000000000000000000000000000000000550acd9284a2369b0344d033ca954d525450100000644d219502000000000000000328cb264772615d394e438d5f3a0e73a8e93898b3e18c0153a3797a130f901c02000005e41d04815000005f0170400d000005f4010002d000000000000000000000000000000000cc000000000000000000000000017800000000000002800000000002300000000000012d0000000178010000000000039000000000000058000000000000000000000000020400000000022e00000000000240000177000000000000000000000000000000000000000000000000c6000000000000000000000000024400000000007f0000000000200000017600000000000000006c00000000007200000000002a000001750a400000000008a000005d0b1000005cc0e601816093300000000000000010400000000000000000000000000000000000000000000000000000000000000001e055800000000000000000000007f4000000000000001df1e000000007dc00000000701f001fc00000689620fc00001d20000000000000008280010800001fa00000000140300000000001a10004500000001aa0000065e29370000000000000000000000000000000000000065a204fc000000000000000008c800000000007b000000dc200640000000000000000000000000000000000000000000000000000000000000000000000000000000000001437240000000000000000000000000000000000000001424a0000000000000000f75bc000000000000000000010058c00000000000000000000000000000095000001f9681700000000000000000035d1d000000000000000000ff6fc000000000000000ec158bf00000001fb000000000030000000000000000000000b600000000115ec006a5f6000000004800000000004c8000000000000000000000000000000000000000000000000000000000001e40000000000000000000000000000000000000000001e3000000000000211000004ec00000008244400000000001d5392c20180800,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4273995776 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s3_4273995776

def c_Sw_m5s3_4273995776 : List ℕ := [0x10ba56f0245630705440b915200a15b1b01570b81550b715911530106f15d00f00700c41e00e3f50b641d04e41303c93300420400720302961504460b0185ed0b561600b0aa0022070232010fb1ff0fa1fd0f71fb0a60b117335311476403b74c0b473c0b373b06d0ad03635108534f08434d08334b05f4700b24580b144811344708275a0601b102a7100586e706b5c00ae5a811259811159711035606298704b4c60034c50384bb00849d0b02090060af0017f00009db1720002ff1a705907c1af1ae0121ab0a905d10f4660611b102a1ad0651a904c1a70563560621b301198704b0005b72ff0630f93551ae3531ad3510f534f0f334d0ef34b0ea2061ac98704b3590f89db17200035606206075b10e0004663572ff0611ab35403141a1aa2040071fb0632030a52010611ff0602070591fd0626121a90b00020ad1a83511a734b1a67631a573a1a446f1a34461a25be06e59710d0ab01334f0f134d0ed1ae01276701905c0151ad0651ab0a91a904c1a70564730fd0571030590ad5b60a31b102a70610946703935307c1b301105b01498704b4c60034c305749b00d2090060af0017f00009db17200075a3572ff0601a176a0334760af5c610c1ac0121a70ae5c110b47103b7651a00ac0020ab01376701947303a1ab0321a904d5c31750b117334b19f3510ec75519e75319d34f0a434d0a346119c73b06d44719b45f19a74706c4531997011986ff19705601505d0370590ad46703935307c1b102a71610a7100587061096f31086e706b1af06a1b301105b01498704b4cb0224c60034c50380af0017f00009db17200075a5b63572ff0a319676206946e0ac5be1071aa0121a91065bb10546b08175f19570e19470a1930ac0020ab01b76d0214790435c91741b102a1ad0ab1a70681b301198704b4cc0094c30574bf0800af0017f00009db1720005c33572ff1ae0b00571751921aa0121ad0ab1a70681a90671b301198704b0005c95c31b01ae1741913540313f20662040072071041fb0632030a52010611ff0601fd0625ea01049b00d2090067f00009db17200073a44635235034e34c34a0b11730205c20aa05c0151ae0120571030591021ad0651ab0a91a904c1a70561b301105b01498704b0007075b74734661b00fd03705c1015b70561a60121ab1901af0a81ad1001a90641b301198704b0004734664482f71b00fc0fb61600b0aa0020ad0ff5fa18f4c60034ab07f0af0017f00009db1720002010b00fb0fd61c01e0aa0020ad0fe5f218e4cc0094a30a70af0017f00009db1720001ff0b00fa0fc61c01e0aa0020ad0555f018d4cc0094a10280af0017f00009db1720001fd0b00f70fa61600b0aa0020ad0555f018c4c60034a10280af0017f00009db1720001fb0b00a60072030291ff0fd1fd0fc2010fb1fb0fa60b01861c01e61600b0aa0020ad03675a07c3520f935518b0b10105eb1763510a634f17534d17434b17335718a2070f720500493204b4cc0094c60034bb00849b00d3590f82090060af0017f00009db17200098704b0042040072070f793204b2030352010301ff02f1fd02e1fb02d2090069db1720009875eb1760072010301fb0631ff0601fd0625ea0100b00020ab0137670a60ad0f674c18920500434f17534d17434b17393204b2070f52030f44c60034ad07e49b00d2090060af0017f00009db1720009873510a60071ff02f1fb0632010611fd0625ea0100b00020ab01b76d1882050043510a60ad07d34d17434b17393204b2070f32030f27660f17460a44cc0094a701a49b00d2090060af0017f00009db17200098734f1750071fd02e1fb0632010611ff0605ea0100b00020ab01b76d18734f0f075e1862050043510a60ad07d34b17393204b2070ef2030ee7660ed7460a34cc0094a701a49b00d2090060af0017f00009db17200098734d1740071fb02d1fd0622030a52010611ff0605ea0100b00020ab0137671853510ec75318434f0a434d0a37471830ad0eb74018220500435307c93204b2070ea75b05f4c60034a102849b00d2090060af0017f00009db17200098734b1731817ed1807ef17f3f217e44617d00617c05a17b7f100d49a17a93204b9861790ae1787f31777eb1767e91757e71747e51737e31720009db172,
0x11ab0321a904d0b106b93300435606230301c1b301198704b4d20cb4ce05d4cc0094cb0224c60034c50384ad07e4a102849d0b00af0017f00009db17200076976574d73d5ce5ca5c25962fe2f62050590841db44b0bd73f0bf6ea12e5ee0c035606249f0897f00009db1720003f73012050ab0590830172a90ca2a507615a00a1571da2ab1d92a71d82a31d756d1236bd1d61550875470880040052ad01615d00f00700c00307c00902615905215302400093256f42742541f41c3f60820172ab0c92a70982a50762a309715a00a2a907515707315504f2ad01615d00f0090261590521530246be0c857403400093256f42742541f3f600307c1d55521d400400500905354312d1580a500302515b04200056e41f4023fc3fa3f215c00606d1d34201d26191d13540314c812c7f00009db1720007692050b106b1d07671cf4721ce41f0483540312040072030352010301ff02f1fd02e1fb02d2070596170415ea0100b00020ab0400ad03677903f75a0394850474660375d412b5c30685b70561a60121af1cd3560621b301198704b4d802c4c60034bb00849b00d2090060af0017f00009db1720002fe1b01ac1aa1a805d05f0963fe0953540312040072030352010301ff02f1fd02e1fb02d2070595f60945ea0100b00020ab01376701974706c4730204530935c204d5a205c1a80121a71cc1ab1cb1ad0c705c01505905f2f712a7121ca2fd1297100582fb1286f31080ad0361af06a75a0605b70631b102a3560621b301105b01498704b4c60034bb0084a701a49b00d2090060af0017f00009db1720002ff05605800a1590921530705620860080050050ec00302515703d15502b56f0ea15b1c940b0c66031c830106f15d00f00700c42402741e00e40709141d04e42304641303c9330042040072030296150445ff12761b03e60b01861c01e61600b0aa0022070232010fb1ff0fa1fd0f71fb0a60b11737521c773b06d45e1c63531144470825ae1c574e12645a1255aa1c474c0b44580b15a81c35971c235108534f08434d08334b05f1ac0121a707c1a90a41ab0a976a03347607471610a6e706b76403b0ad0361af06a47008b75a0605b70631b102a7100583560621b301198704b4cc0094cb0224c60034c50384bb0084b30c54af0902090060af0017f00009db1720002ff05905f1c115200a1591245731c056d12300042241c15c15a1561540050ec00500303400512257504f55612115400a1570ea00902615905215302400056f42541f40a40615c15a0060ea1bf00400500303457507355a12000042540a1570080060ea0050030340050c357507354c11f15600a1550a900902615302456e0a53fb11e5f31be7421bd15b1bc44e1bb15911d30106f15d00f00700c3fd07242402741e00e3ff05141d04e9330042040072030296150445f511c60b0185f705b61c01e61600b0aa0022070232010fb1ff0fa1fd0f71fb0a60b11733531ba59e1b973b06d4470825971b876403b74604574411b0ad03635108534f08434d08334b05f47008b45208f45011a75a0601b102a7100586e706b5a20c45a011935606298704b4cc0094c60034c50384bb0084a701a4a50714a30a72090060af0017f00009db1720002ff1ab0590a900500303400505a57504f54e08e0004253fe1550080060a91b754b1b60080050050c354c0c215200a00302515703d15502b00056e41f3fc3fa15c15a1580060a50050050c10090bc54808d5470bb15200a00302515502b56f0a41591b51571b415b1b330106f15d00f00700c3f70c042402741e00e3f905041d04e9330042040072030295ef0bf5f10be61504460b01861c01e61600b0aa0022070232010fb1ff0fa1fd0f71fb0a60b11733531b273b06d4470825971b176403b74008c73e0bd0ad03635108534f08434d08334b05f47008b44c08a44a11875a0601b102a7100586e706b59c11759a11635606298704b4cc0094c60034c50384bb0084a102849f0892090060af0017f00009db1720002ff1a90590a400500303400508857504f54608715400a00902615302400056f42541f3f615c15a1581560060a40050090bc0050ba5470bb5440b915200a00302515502b00056e41f3f63f415c15a1581560060a3005003025009086005,
0x101a4a50714a30a749b00d2090060af0017f00009db1720001a90b005c0380172ab0c92a90ca2a70982a50762a309715a0ea00902656e06d2ad01615d00f00700c00093242541f40a4064023fc3fa3f206d0381b114042402720400720313f60f13e75e08146a1365ba10661c01e0aa0022070232010fb1ff0fa1fd0f71fb0a65c90670580150ad03635606205b01498704b4cc0094bf0802090060af0017f00009db1720001a90b005c05603801505d05905909d2060074730a32050382030352010301ff02f1fd02e1fb02d5c204d0570445ea01005b01498704b49b00d2090067f00009db1720001b01a90b104e1f475b10e35403141209f20400720713d46705e2030352010301ff02f1fd02e1fb02d5b704c60a07a5ea0103560624bb00849b00d2090067f00009db1720001a90b10570440cd05801505d09345206c47509b7460963fe09576906b3540315f60940b00020ab0385c41f35a205c0ad03635606205b01498704b4a701a0af0017f00009db1720002051b01a905603803675a03946603705c01505908f4530455b704c5a205c74707d35606205b01498704b4bb0084a701a7f00009db1720001a90ad0560360172a70982a50762a309715a00a2ab0d52a90d41570d31550876c309e54f05a54708800400500307c42304661b03e76a03347607471613c2fc01d30113b41c08200902615905215302456e0443f70c05ef0bf3f90505f10be4070915ff12773e0bd74008c74e12671108b44a11844c08a45a1252fb0d271813a5aa1f259c11759a11647103b7650383ff0515f705b74604545208f0580152f90d105d0202ad01615d00f00700c42607847802142402747201941e00e9330042ff0582f70645c90675c204d5a205c61e07776c01b61c01e76601361600b35606230301c05b01498704b4ce05d4cc0094cb0224c60034af0904a701a4a102849f0897f00009db1720002051b01a90ab0560381225561f100400500909954913015804400700c00302500093256e41f4063f83f60440bc5470bb0080050050c154808d15200a15d00f00700c00302515b04215703d15502b00093256e41f3f83f615804406f30001d2fd12941d04e7101f05c11ef6150444701ee2fb0d22f90d171813a05d02047802147209d2f70645c90675c204d76c01b35606230301c98704b4cc0094c50387f00009db1720007652fe2051a90ab05903800a1590921530705620860080050050ec00302515b04215703d15502b56f08241d04e41303c42304642607842402741e00e61504460b01861b03e3f708361e07761c01e61600b0aa0020b106b20408534d1ed3511ec34f0f076403b4700b20ad03675a03946610276809b4740cd5c41eb47209d5c20aa15d00f00700c93313976a03376206975e08130001d47613846e13746a1362fd0d02fb0cf2f90ce2f70a85c609c5c01355be06e5ba1345b606a1ae0121a708405801505d05f2ff05835606230301c1b301105b01498704b4ce05d4cc0094cb0224c60034c50384bb0080af0017f00009db1720001b01ac1aa1a80560a40a32030352010301ff02f1fd02e5ea0100b008549b00d7f00009db17200076547335034e34c2040ac0850072071332030352010301ff02f1fd02e1fb02d6291325ea0100b008520508474c0b44580b10ad0eb73c0b34481132f71014841315d412b5cf1ea5cb1e976809b4740cd5c41e876403b4700b25c00ae5a811274008c44c08a59c12f5981115971105c306835606298704b4d802c4a102849b00d2090067f00009db1720002fe1a705c0590841e72060071fb02d6170415ea0104c600349b00d2090067f00009db1720004732042022001fe1fc0b10a31e66150442020070aa0022070232010fb1ff0fa1fd0f71fb0a63560624c50382090060af0017f00009db1720007652040b00ac08503347607476b03e71609a61a0464220ec0040050090995491301580a300302515b04215703d15502b56f0823f708330001d2f91e52fb1e471e1e371a1e247e1e147a1e07721df76e1de3f90505f10be74008c44c08a59c12f1a60121ad1dd2fd0cc7121dc1b10793f50b641d04e42607842402747201941e00e5ed0b561504461e07761c01e76601361600b0aa0020ad0f615d00f00700c1af0aa,
0x100400500907b76906b3540310b00020ab00b61700e00700c9330042040064c60030af0017f00009db17200041e1530ac00200700a1590da1530a257521100400500314f42514000914d15d00f00700c9330dd41214e5c92101b00a41ad04905703a1ab0325b60375d50475c302046703948403f47802147201975b01877804076c01b7660130aa0020ad01f60a0292020072070232010fb1ff0fa1fd0f71fb0a615b04215703d15502b56f03005c02f0b102d5630351a90363560624d802c4cc0094c60034bb0082090060af0017f00009db17200020400605f1ad0491ab0325d50475c30202ff06048403f47201975b0187780407660130aa0020ad01f1b10dd60a02993200f20200715c00a2070232010fb1ff0fa1fd0f71fb0a615b04205c02f0b102d56f0301590921570e01550df1530701a90363560624d802c4c60034bb0082090060af0017f00009db17200056320403500a1570e01550df56214f00200515b02e0050de15d00f00700c41214e00914d41f0799330dd1b005f1ad0491ab0325b60375d50475c30204670392ff06048403f47201975b0187780407660130aa0020ad01f60a0292020072070232010fb1ff0fa1fd0f71fb0a60b102d05c02f1590521530241a90363560624d802c4c60034bb0082090060af0017f00009db17200056f20403001d3010542f70d92f90a12fb0a01b00121ad10c1ab1072fd13c5c71381af06e5bf1371a708471707447703376b03e61a14a46f0697630db61214905801505702f2ff06075b0180aa0020ad01f60a0292020072070232010fb1ff0fa1fd0f71fb0a60b102d1a903635606230301c1b301105b01498704b4cb0224c30574bb0082090060af0017f00009db17200020405c02f00500303400514c57507356a0dc15600a15502f15b02e00902615905215302456e03041720f41d13b42020e70b10571110b71420d46b0815c01355ba13415d00f00700c93313941e14447420c47103b75f13e42420b42309a41b14b7170af70f0ac5c609c5be06e1ae1741b105430001d2fb0d22f920a2fd0cc2f712a7682097650853510f434f0f234d0ee60e13f7182087121435c80435c203a47703346f0692ff06047802147201976b03e7630db75b01876c01b7660130aa0020ad01f61a14a61214960a0292020072070232010fb1ff0fa1fd0f71fb0a60b102d35606230301c98704b4cc0094cb0224c812c4c60034c30574bf0804bb0082090060af0017f00009db17200020405c05702f00a1590da1530a25751480080050050ec00302515b04215703d15502b00056e42542242141f41c15c00603020700400500303457504f56614700042541615500800602f0c92aa0172a90ca2a70982a50762a30972ad01600093215b00802e10d1ae0121b105430001d2fb2062f92052f72041a70562fd1466ea2035962021ab1455c62017162002ff0631ad0655b605e0560384761ff47b1fe46613d48513344a1fd05d0594461044730a32060072030352010301ff02f1fd02e1fb02d61f1fc62913261a1fb5ee1fa60a07a5ea0101a903630301c1b301198704b4d802c4ce05d4cb0224bb00849f08949b00d2090067f00009db1720002040b102d01d3010542f70d92f90a12fb0a02fd0d81b00a41ab0325c309d1ad0495d51310580152ff0581a903630301c05b01498704b00048447a47205c0560380963fe09535403174706c20400745309320705905c05430001d2f90a12fb0a02fd0d81b004e2ff0580570442030352010301ff02f1fd02e1fb02d5f60945ea0100b00362f70645a205c35606230301c98704b4a701a49b00d2090067f00009db1720001a90360360ac0020ab01305705e76701946603747302005c0385c204d5b704c3560624c60030af0017f00009db1720001a90b003601d3011442fd0cc7121434720197661f92fb12861700e41f06d6f31f83fb11e3f31f742402761c1f64030d75fb0ff45304574707d5f30fe5eb1f53fd07240b0c640709193300420400720302960b01f6031425ff1415f50d60ac0020ab01b76d0212ff06147904346705e0560385c90672f90d12070232010fb1ff0fa1fd0f71fb0a62f70645b704c5a205c35606230301c98704b4cc0094c60034bb0084b30c54af0904ab07f4a7,
0x10315a72190004794564521ab0120495d50471ac01205c01c1af0301b102d2ff01d1a90361b301198704b0004853001aa1a601105e4660615b70630560583560620002ff01d02641e00e61600b0aa0020ad0555f00503f809956e04254915d0b107a60b09f41300700802e9330042040064c60034bb0084a10280af0017f00009db17200015b00201807b0b00020ab00b0ad05561700e5f005041f0263f809900802e56e04254915d15a00a15702915300715501d15901815d00f9330042040064c60034a10280af0017f00009db1720004130020070475d404905c01c1ac0121ab11d1a71151af0301b102d2ff06075b01830102348403f7780400aa0020b104161604841e02f0ad01f60a03c9330042040061a90363560621b301198704b4d802c4c60034bb0080af0017f00009db1720004131590020182186be0e52aa0172a915c00400500907b0b00020ab00b2a70e42a50e32a30e261700e2ad01600700c9330042040064c60030af0017f00009db17200041e1590ac00202f0314530451aa01c74705b2ff0604780215f605175b01876c01b3fe05a0aa0020040051a70b80b104100902630102361604841e02f1b102a05d0290ad01f60a03c56e03d54e0d300700c9330042040063560624cc0094c60034bb0084a701a0af0017f00009db1720004131570020290314530451aa01c74705b2ff0604780215f605175b01876c01b3fe05a0aa0020040051a70b70b104100902630102361604841e02f1b102a0ad01f05d02960a03c56e02b54e08e00700c9330042040063560624cc0094c60034bb0084a701a0af0017f00009db17200041315500201d01d2fd1522fb1512f91502f71001ac0121af0301b102d1a903630301c1b301198704b0003002fe1aa1a605c01c08f0580150570435c91741af09c5c71455c20325a20c41b102a05b01498704b0004794521ab05c0310d02fc01d2fb0cf2f90ce2f70a830301c98704b0003002fe1af0300de00400500907b0b00020ab00b61700e00700c9330042040064c60030af0017f00009db17200056f41e0ac00202f05430002d2ff02a98704b0001b105c02a07b0b00020080050ab00b0050de61700e41f02330002d2ff02a1b00290ad01f60a03c00700c93300420400698704b4c60034bb0080af0017f00009db17200056f41305d0020290655b60371ac05f2ff06146702f1ab0291a903635606200060b1b005d02909b47421776906b5c52160b00020ab04077903f4850475d40491ac0a405705e5b710f1ab0290ad01f2040061a90363560624d802c4bb0080af0017f00009db17200060b4671b005d02f0963fe09574706c3540315f60944530930b00020ab0137670194730200ad01f5c20325a20c42040063560624c60034bb0084a701a0af0017f00009db17200060b1ab05d02905f1ad0491ab0325d50475c302005c0294490b345111b73d0b574511c5ec0b65f40723fc0c33f40ba47703376b03e61a04642209e6c20d52aa0172a715b2a90752a515a6c61596be1586ca1570040052a30e10091484670391b102d2ff06048403f42a15642607847802142402747201975b01877804062215561e07776c01b61c01e7660130aa0020b104130102361604841e0075440b90ad01f60a03c57b1545771535740a256f02454c0c22ad01600700c9330042040061a90363560624d802c4d20cb4ce05d4cc0094cb0224c60034bb0084a507149d0b00af0017f00009db1720004131530020070d92f601d2f90a12fb0a02fd0d830301c98704b0003002fe1b102d01d2fd1522fb1512f91501ac0a405703a1ab0325c30291af02d2f70fc1a903630301c98704b0004794764734664504483002fe1b005c02901d2fd0d02fb0cf2f90ce30301c98704b0003002fe2f61af02d1195a111a1aa0121ad0ab1a70680580150570435c91741a90361b301105b01498704b0005c34794501b01ae05c02906a1ae1745c80435c203a0560150590ad5b70fd1b105405d02370621546703947802147201975b01876c01b7660130aa0020ad01f0b104160a03c61604820400635606205b01498704b4cc0094c60034bb0080af0017f00009db17200041f4133010230fd1b10795b60375c302000070747346641f05d023214421213570212,
0x10533f304a00802e54316815a0081550001530090020059330042040060000002394070916a62385ff1412a80170ac0022ab0e52a72370b10106bf16d5eb0662a50e92a30e856e02b5561210090533f304a5431690ab00b61700e41f0070020052ad0169330042040064c60034af09049b00d0af0017f00009db1720001550002362aa0172a91712a716c2a52356b52346a517069d16b69923341523240516f3fd0723f905060d2315fd16e5f50d65f10552a30e156423055422f54c0c254808d0ac0020b10105eb0660090533f304a54322e0ab00b61700e41f0070020052ad0169330042040064c60034bd22d4ad07e4a50714a102849b00d0af0017f00009db17200015300922c4230466c20d561b1612aa0172a70e42a50e32a30e25721242a91716a517055422b40516f5fd16e0ac0020b10105eb0663f304a54312d15800a1570080ab00b61700e41f0070020052ad01615d00f9330042040064cb0224c60034ad07e49b00d0af0017f00009db17200015a15415200822a40b0c66aa2296031422a80172a50e72a30e62ab0e56bf16d56e03d55a1202a716c69d16b54c11f3fd0725f50d60ac0020b10105eb0663f304a54316a0ab00b61700e41f0070020052ad0169330042040064c60034b30c54a507149b00d0af0017f00009db17200015700816461322841a2270ac0020ab01e6ba22661d0272aa0172a715e56a0dc2a90754250340090533f304a2a50e72a30e654316a15600a15b2251590da1530a20b10416be0c85750076160481550080020052ad01615d00f9330042040064cc0094c60034c30570af0017f00009db17200041f0072242aa0172a72236b722269f2214172203ff05160f21f5f716756614754e08e0ac0020ab01e2a50e961d0270090532a90754250340b10413f304a6be0c85750076160482a30e85431690020052ad0169330042040064cc0094c60034bf0804a701a0af0017f00009db17200041f1550080533f304a00802e54316815a00a15905215302456e02515707315504f00200515d00f93300420400600057541f00709215800a1570e01550df15307056208641300715b01800800515d00f9330042040060000020050b71b102d1a60113010131ab01245716374b1625fa0d742209e4021606c20d46a215f2a80172a721e48403f4780214530456c421d77804076c01b74705b3f608842402741e00e61c01e61600b0aa0020ad1675f60513fe05a5460872a50e92a30e857504f54e08e15400a15701c15901f2ab1660b107a6b316560b09f15302300400541300715b02e2ff01d2ad01615d00f00700c9330042040063560624d802c4cc0094c60034bb0084ab07f4a701a0af0017f00009db1720000080020051741af09c5c203a5c80435c70af1b102a05601505d0204770334720192fd14676b03e76601371609a6ea12e05908347802161a04676c01b20400635606205b01498704b4cc0094cb0224c60037f00009db17200042341f3f73011aa0ab0130a41b10791ad0c705703a5c30201a903600047341f2fc1aa05d02015a2a40172a715b6ca1576c615942a15642607862215561e0772a90756be15841e00e61600b0aa0020ad0555f00503f80c157b1545771532ab1660b107a6b316560b09f0040054130072a30e156f02454808d2ad01600700c9330042040064d20cb4ce05d4c60034bb0084a10280af0017f00009db17200015300800202315c2a80172a70e42a50e32a30e22ad0169330042040060002aa15900801f0a41b107905703a1ad0c75c302005c01f46f0692fd21c7630db70e14b0590746f221b61216441a14c71609a30001c1ab01245304574705b5f60513fe05a54e0d347703345716348403f47802147201941e00e76b03e74b16277804076c01b76601361600b0aa0020ad16161a0465fa0d742209e4021606c20d46a215f2a80172a715e2a50e72a30e656a0dc2ad0169330042040061a90363560624d802c4cc0094cb0224c60034c30574ab07f4a701a0af0017f00009db1720002aa1570b000800501c06e5bf0ac1ae1745c203a5c80431b102a05601505b01498704b00070f47947346e05c05801f0b81a60111b102d2ff01d9330042040060004853001aa15701c21a05c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4273995776 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4273995776) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4273995776 12 c_Sw_m5s3_4273995776 (by decide +kernel)

theorem lb_m5s3_4273995776 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4273995776 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4273995776 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4273995776

def f_m5s3_4277141504 (x : Fin 5 → Bool) : Bool := (4277141504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4277141504 : List ℕ := [0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000badd2e772b88000000000000000000000000000000000000000000000000000000000000920000000006f0e78b000009eb0000000000000000000000000000d88000000000034c00000038271d838c0000000000000000015600000000000390000000000015f4c8574800000000000000000001309780000000000000000000297b70000000000000000000000001b6000036600004b801b2000000000000000000000000000000000000000000000000025a000000397b500000000000000012c000000000000000000000000000000027e007a000000040000bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000384000000000000000000005b000023c000000001c92c0005e00000000000000000000000000000000000000004f400000000000000000000e000000000000000f000000b8011d004723600000026800000000000000000000550009a0000000000000000de0020000000000000009361a345000000000000000031400000000000000000000768000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000000025000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000001500000002de00000000000cb8000000000000000000024e0000000016e000000000000000000000000000000024400000000000b6800005c561082c150a04c240000000d06700198ca00000000000000018e000000000000032400000000000000000000000000000533a54aa200006a80000cd0000000006b800001d0000000000020abc0071f8c000000000c8000000000000000000000000000000000000000000000a841ca90b1a3017e000000000000000000000000000000069000000000000000000346000011a2200001fcfc00000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006240000c38000000000000000c88000000000000000000000000000000000000000000000000000000000000006fa12be9cd269000000000000000000000000000000000000000000000000000000000a2e652579000000000000010a000040dee89000030a8f000000000007400000000000000003cc00000000000005280205425c1449c00000000132000000000003a8000000000000037000008e3d1e49600000000000005e80000da2a4000000000000000000018f000000000000000000000000000000000000000000000930000000000000000000000000000000000000000000000000000730000000c680000000000000009280000000000000000000000008f8016383c121f02a40c0900c090780c1a0e,
0x1000000000000013ac50000000000000000000000000000000000000000042c200000013abdbe97a00000000000000000000000000000ce68000000000000000021b3e00000000043000026f9e890034a00000000000000000000000000000000000000000000000000000000000000000000000193bf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192000000000000000000000000000000000000000000000000000000000000000000000063b0800000000001e40000000005f00000000000000000000000000000000000000000000000000000000000000000000013800000000000000009100000012300000000082404000056ef400007b230000000000a1845b80000000000000000000001cf9f00000000000000000038800000000001a7000020000e89c38400e1bd49400000000000998000000000000000e6801de00000000000003c1bae800000014465a055c0000528c00000000000000000000000000000000001dc0000000000000000000000000000000000019000730000000000000000000000000000000000000000000000000000000012b00000000000000000000000000000000000000000000000000000000000000000000000000003592a00000000000000018e005340000000000000004a40000000000000000000000000000000000024200000000059002c80000000007c0000000000000000000000000009c0000000000000000000026c00000000000000000000000000000000000000000007400000000000000000000ba006ac0000000000000000d801af00002d00000000400072800000000000000000268000000000000000000000000000000000000000000000000000000000000000f811e241800d40033d9800000000000000000000000007800000000000005980000160000000000000000b2800560000002d800000000000000000000000000000000000000000000000000000000000000000000000000000028200000000169000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032800000000000b3800000000000000000000000000000000000000000000000000000000000000000000000000c400000038000df8000000000000000000000000000000000000014400000000000002840000000000000000000000001d800001f8000000005180000000000000003c400000000000004500076490000000000073800a0000000000000000000000000000000000000000000000bf3eefa00000000000000000000000000000000000000006880000538000000000034200458000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000605dea000015300000000000000000000000000000000000000002ed0800000000000000000014de2ef188b452260090355a4d066800000000000000000000000000000000000000000000000004c2a9a4a46a359b21f0e86c3377badcee14c482380000000000000000000168ff7f3f566b6a3aedf8f9483e0b488725aa356b0f1f7a75d6528c0a0200002b817040300000af864621b0008ec001000e00000002580000000012a0000000000000000000000068000000000ae000000000000f80000000007000000000000940000000009d800000000001b80000000015b020000000000026200000000000190000000000980000000001600b156b0c00000000000003a400000000000000000000000034c00000000000000000000000000000000036800000000000000056400000000000000000000000020c0000000022a0000561b00000000000000002aed600002ac07b1802c8390000000000000000000000000000000000990000000000000000004c000000000000000000000000000002aa000000045ca0000000000000000b96f8000000a180000001695801c800002a8b5128000000000000000000012e000000000000000000009e000000000000000000378ee00005f00000000404e000000000009a800000000000000068bb0880000000000000339ce3500000004100001042a198000000000000000c40000000000000000003ac0000000000000000000000000000000000023200cb000000000000000000000000000000000000000000000000000000001b600000000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000022e00ca80000000000000006c800000000000000000000000000000000000001ae0000000000aaf000c27b00000000000000000032000000000000000000000009f6200000000000000004f318000000000000000000004500000ea0000000da0000000019b0000001a9d400000009b0000000d68dc0000000007b9d608038a00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4277141504 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4277141504

def c_Sw_m5s3_4277141504 : List ℕ := [0x10172ff03a2fd04871703c70713671c07471813505800c2fb0a505703605d02047701f46702a47c01c47803546e01076b02475b03277002176c02c76200f0aa0020ad02961a02e60a0272020052050cc2a30872ad01800701a93302215d17957817820702820111c1ff11b1fd11a1fb11957508855e0a85430862f90472f70465cd0735c90395be0330b10093560a230301605b00b9870c94d00194cc01e4cb01b4c20034bb00a49b0062090040af0017f00009db1550005ea1ab1550a30a335517735317635111734f11534d11334b1122061759870c93590a29db1550003560a20172ff03a2fd0483010a671703c70908505800c2fb0a505703605d02047701f46902b47803546e0103560a33550e476b02475d03461a05760c06e42204f4140ef6c204e6b40712aa0232a70722a90706c40ac6ba06f42405a41a02d76c02c61c05576200f6120260aa0020ad13461013341813200400d00315734b0cc34d0cf35311f3510d434f0d12a50590090582a30872ad0180b10092f90472f70465c90395be03357508856b0505681313f30ab93301d30301605b00b9870c94cc01e4cb01b4c20034c11304bd02549b0063590a20af0017f00009db1550005ea5422051ab1550060cc0232ab0aa2a912f2a712e6b70ee6af0ed4170a940f0ec60f0eb6070ea0ac0020ab0262a505961302d00905841b0493f303d2a30872ad01856b0505660e955e0a854308693301d4c20034bf0314b70e80af0017f00009db1550002051ab1550b00031570232ab0712a912d2a712c2a512b6b50e76a512a69d12969912841506e4051273fd0a73f912660d0e65fd0da5f50835f10d80ac0020ab02661302d41b04900200d0051562a30e32ad01893301d56b04d56406d55412554c0e55481244c20034bd0254ad0d94a50824a10d70af0017f00009db1550002051ab1530b00080061560172ff03a2fd0483010a671703c70908505800c2fb0a505703605d02047803547701f46902b46e0103560a33550e476b02461a05742204f6c204e2aa0232a71232a30e32a90702a50e26c61220090e16ba06f4260e041c0df41a02d75d03461e0de76c02c6140dd76200f6120260aa0020ad0d660c06e5ec1212ad0184140dc3f412034b0cc34d0cf35311f3510d493301d34f0d12f90472f70465c90395be03357708456c0a456b04d56406d54411e30301605b00b9870c94ce0564cc01e4cb01b4c40db4c20034bd02549d0d53590a20af0017f00009db1550002051ab1530b00051561742aa0232a91732a71722a51712a31700006d02ac11d11c6120260aa0020ad0da5fc16f4c20034ad0d90af0017f00009db1550002010b011c11d61c0550aa0020ad0835f416e4cc01e4a50820af0017f00009db1550001ff0b011b11b6120260aa0020ad0d85f016d4c20034a10d70af0017f00009db1550001fd0b011a11a6120260aa0020ad0d65ec16c4c200349d0d50af0017f00009db1550001fb0b01190052030271ff11d20111c1fd11b1fb11a60b03261c0556120260aa0020ad08175a16b3520a335516a0b10095eb15a35115934f15834d15734b15635716920711920501d9320c94cc01e4c20034bb00a49b0063590a22090040af0017f00009db1550009870c901d2040052071199320c92030152010141ff0131fd0121fb0112090049db1550009875eb15a0052030152010141ff0131fd0121fb0115ea0090b00020ad1187521680ab00f2071172050d47630d34c20034b30d249b0062090040af0017f00009db1550009873511590052030152010141ff0131fd0121fb0115ea0090b00020ab02c76d1670ad1167421662071152050d14cc01e4a311449b0062090040af0017f00009db15500098734f1580052030152010141ff0131fd0121fb0115ea0090b00020ad0d075e1650ab00f2071132050cf7630ce4c20034bf03149b0062090040af0017f00009db15500098734d1570052030152010141ff0131fd0121fb0115ea0090b00020ad0cd75c1640ab00f2071122050cc7630cb4c20034bd02549b0062090040af0017f00009db15500098734b1561637ef1627ed1614461604120ca00615f05a15e7f100649a15d9320c998615c0ae15b7f315a7eb1597e91587e71577e51567e31550009db155,
0x10112090049db1550005eb1ab0cc00e1591021530a415b1011570b757510056d0e156b0ff42405a41c0df41a02d61c0556140dd6120260aa0020ad07a5ea0ab3f20580b105c0080a554308615d0301550a393301d4cc01e4c40db4c200349b0060af0017f00009db1550002051ab0a50232ab0b32a90fe2a70fd2a50fc2a30b215a00e1590d440b1971570b03fb1966031955f319442405a41a02d61c0556120260aa0020ad11675214074219345e19244e1911531560b10d10580a55ae13f59e1902ad01815d03000701a93301d1550a33560a24cc01e4c20034b30d24a31140af0017f00009db1550002051ab0080a518f00400d00304956b14155a18e00041b40a1590080060d418d00400d00308b5750f654a18c0004253fa1570080060b004e2aa0236c30b62a90b52a30fb57208e15800e15b18b2a518a3010fa41b1131570f62a707257408b6c40f500200d0050b04111891b118860918742405a61c14270e0f946e0a54230573fd0a761b0b45f50830ac0020ab02c76d03547903605600c05d1121531560090583f30ab5eb0d45a01865430862ad01815d03000701a93301d0b10d11550a35c90393560a205b00b9870c94cc01e4cb01b4b91854a50820af0017f00009db1550002051ab0580a50583f30b10080f86930f32a60232a508f2a30f715600e15b18415908e5731832ad0182ab04e2a90af5430869330226c304f00042241015c1541520050b00b015a00e15918215718115508615318000054315c0860232ab0b32a30b215a00e1570f62a707257408b6c40f542405a61c1422a90702a50e21591410ac0026ba0f456a0490ab02c00200d15315676d0352ad01815d03000701a47903693301d1550a30b10d15c90393560a24cc01e0af0017f00009db15500041b2051ab05700800411317f6ff17e2fc01730117d2ff17c41a02d61217b45f1407531182fb0a570f17a0ac00205d1120ab00f0b10d12f90472f70465be0335ae13f7630103560a23030169870c94c20034b30d20af0017f00009db15500046e2051ab0570a513859606244706173b0600ac0020ab00f76301046f0205be0333560a24c200349b0060af0017f00009db1550001ab0b005d11200c05703605d02047803546e01076c02c76200f0aa0025c90395be0330ad07a3560a205b00b9870c94cc01e4c200349b0060af0017f00009db1550005eb1ab0b00580d400e15b0b015908d15707915304a54203d56205f00200d00505e6d011d2ad01815d03000701a43105d41208c3f204193301d1550a300905c62903860a0405ea0094d80374bb00a49b0067f00009db1550002051ab0b10d105e00400d43105d00905c6290380b00020ab00f76301046f02005c00c0570d46d011d00303d2ad01800701a3f204193301d2040050ad07a2070cc2030152010141ff0131fd0121fb0115ea0a30590d15be0335430863560a205b00b9870c94d80374c200349b0062090040af0017f00009db1550001ab1550a300e15b0b015908d15707915507815304a54203d56205f00200d00505e43105d41208c00905c62903860a0400b00026d011d0ab02c2ad01815d03000701a76d0353f204193301d4790362040055c90390ad07a2070cc2030152010141ff0131fd0121fb0113560a24d80374cc01e4bb00a49b0062090040af0017f00009db1550005eb1ab0570d40232a90702ab13e2a70f36ba06f6920b100400d2a505900913d41e13c41a02d61613b6120260aa0020b10cf76207b46e13900303d2a30872ad01800701a3f204193301d2040050ad07a2070cc2030152010141ff0131fd0121fb0115ea0a35be03356e0f256b0505430863560a24c613a4c200349b0062090040af0017f00009db1550001ab1550590d100e15b0b015908d15707915507815304a54203d56205f00200d00505e6d011d2ad01815d03000701a43105d41208c3f204193301d00905c62903860a0405ea0094d80374bb00a49b0067f00009db1550007632050b10cf13946f07705800c05d02f6130760570f15be0335971380b002844605b3560a205b00b9870c94c20037f00009db1550005eb2071ab0cc0232a90af2a70722ab0ae6c304f6c40ac6b30ad00400d2a505900308b00913741308a4240f0423089428075300,
0x10671ad0661a90651a70645d506305800c05704846609248507f05d02f44605b2060052030152010141ff0131fd0121fb01162903860a0405ea0090b00471ab0333030161b300705b00b9870c94d80374bb00a49b0062090047f00009db15500093242441d41a4122040731a45b70451b00081af1081ad0bd1a91481a71475960f11ab0331b30079870c90004674474120570480081af0531ad0521b10451a907e1a707d5bf0205cd0445b604205c00c05704705904646b03b46902b47701f46702a47c01c46e01075f04375d03476b02475b03277002176200f0aa0020ad02961a02e60e04c60c03f60a02720200520702820111c1ff11b1fd11a1fb1191ab0333560a21b300705b00b9870c94d00194cb01b4c20034bf0314bd0254bb00a2090040af0017f00009db15500093242441a4122040b00471071b11063010fa5be0bc70e0f935510546e01076200f3560a24c20037f00009db15500093242441a2040ab0570470172fb05130104b1b00081a91a31a71a22f91a12f71a02fd0485bb19f5b919e05d0425b719d1af1041ad0bb5c719c70b19b7090852ff03a71703c1ab0333030161b30079870c900047646a4684660590460b32aa0232a90fe2a70fd2a50fc2a30b22ad01800093215b0080390232ab0b32a90fe2a70fd2a50fc2a30b215a00e2ad01815d03093307c3000172fb03e71c0741590dc1530a61570915780d20090d12ff03a2fd04871703c05800c05703605d02047701f47c01c47803546e01076b02477002176c02c76200f0aa0020ad02961a02e60a02720200520702820111c1ff11b1fd11a1fb1190b10095eb0cc1550a32050a52f90472f70465cd0735c90395be0333560a230301605b00b9870c94d00194cc01e4cb01b4c20034bb00a49b0062090040af0017f00009db1550001ab03300d0030b600504f6c204e2aa0232a90b52a71462a50ba2a30fb2ad01800701a42308993307c3000172fb03e2ff03a2fd04871c07471703c05800c05703605d02047701f47c01c47803546e01076b02477002176c02c76200f0aa0020ad02961a02e60a02720200520702820111c1ff11b1fd11a1fb1190b10090090d15eb0cc2050a52f90472f70465cd0735c90395be03357208e3560a230301605b00b9870c94d00194cc01e4cb01b4c20034bb00a49b0062090040af0017f00009db1550001ab1590dc0dc4150a600400d00310342614571a19a5cb19900701a93307c3000172fb03e2ff03a2fd04871c07471703c70908505800c05703605d02047701f46902b47c01c47a0b947803546e01076b02475d03477002176e0b876c02c76200f0aa0020ad02961a02e60c03f60a02720200520702820111c1ff11b1fd11a1fb1190b10090090d15eb0cc2050a52f90472f70465cd0735c90395be03357708456406d3560a230301605b00b9870c94d00194ce0564cc01e4cb01b4c20034bd0254bb00a49b0062090040af0017f00009db1550001ab1530a60232a70f82a508f2a30f715600e15b14415919815306d2a90af2ab0715650dc6c304f6b50ef00400d0030902ad01815d03000701a4150a642308942807593307c3000172fb03e2ff03a2fd04871c07471703c70908505800c05703605d02047701f46902b47c01c47803546e01076b02475d03477002176c02c76200f0aa0020ad02961a02e60c03f60a02720200520702820111c1ff11b1fd11a1fb1190b10090090d15eb0cc1550a32050a52f90472f70465cd0735c90395be0333560a230301605b00b9870c94d00194cc01e4cb01b4c20034bd0254bb00a49b0062090040af0017f00009db1550005781ab0d213757814415a00e15707915304a56214341308a7071361591025751004240f071813515d03042807593307c3000172fb03e2ff03a2fd04871c07471703c05800c05703605d02047701f46702a47c01c47803546e01076b02475b03277002176c02c76200f0aa0020ad02961a02e60a02720200520702820111c1ff11b1fd11a1fb1190b10095eb0cc1550a32050a52f90472f70465cd0735c90395be0333560a230301605b00b9870c94d00194cc01e4cb01b4c20034bb00a49b0062090040af0017f00009db1550001ab0090d10cc2060052050a52030152010141ff0131fd0121fb,
0x141a4123fa20415c1580080030730081ad0521af0531b10451a907e1a707d5cd0445bf0205b604205c00c05708242710357708415200e1570b005904646b03b46902b46702a47701f47c01c47a0b935510546e01075f04375d03475b03276b02477002176e0b876200f0aa0020ad02961a02e60e04c60c03f60a02742404715508315b0392020050070ca93302220702820111c1ff11b1fd11a1fb1191ab0333560a21b300705b00b9870c94d00194ce0564cb01b4c20034bf0314bd0254bb00a2090040af0017f00009db15500041a4123fa20415c1580b000800307312515200e1571b31550a855512a55f0ed40f0ec4051276ae12f6070ea5fd0da2a80232a31b22a51b10ac0020b10092a70365eb0410090583f303d0ab0262ad0185430862ab14a61302d93301d4c20034b70e84ad0d949b0060af0017f00009db1550006ab6a76a541a20515c15a1580030720020ab0260ad0ea0b100961302d6060ec5eb04141b04940e0ed3f303d00200d00507420403657508856813156b05055e0a815400e1570f81591461530736c50726be1b06ba1af6b31096ae12e6d011d15b0392ad01800701a5430869330224c20034b70e849b0060af0017f00009db1550002a715c0080361346101330ac0020ab05561d05a4250ac4181320b103862805d43005e4d80374cc01e4c11300af0017f00009db1550006d16c45745692050050740081ad0521af0531b10451a907e1a707d5cd0445bf0205b604205c00c0570363551ae05904646b03b46902b46702a47701f47c01c47803546e01075f04375d03475b03276b02477002176c02c76200f0aa0020ad0294130804250ac61a02e60e04c60c03f60a02700400d20200500308320702820111c1ff11b1fd11a1fb1190b107400701a57508856e0f25630781ab0333560a21b300705b00b9870c94d00194cc01e4cb01b4c20034bf0314bd0254bb00a2090040af0017f00009db1550009326c46bf6bb6b22041550080361071b11ad3010f05c80367181ac00093247942435420405703608b42404741b04941305f57508856b0505630780009322041550b00030830172f706a2f90692fb0512fd0682ff05430104b1b00081af0671ad0661a90651a70645d506305800c05704841305f00200d00507446f07746609248507f05d02f44605b2060052030152010141ff0131fd0121fb01161307662903860a0405ea0091ab0333030161b300705b00b9870c94d80374c20034bb00a49b0062090047f00009db1550006bf6bb6b256f5622040b10080060740172f706a2f90692fb0512fd0682ff05430104b1b00081af0671ad0661a90651a70645d506305800c0570484130801ab0333030161b300705b00b9870c90006bb6b256248446e46744705c0050740172f706a2f90692fb0512fd0682ff05430104b1b00081af0671ad0661a90651a70645d506305800c05704846609248507f05d02f44605b2060052050412030152010141ff0131fd0121fb01162903860a0405ea0090b00744271223fc1ab3f30b141308000400d0030736c71236930f354c0e500701a6b310954308693302257708456304a1ab0333030161b300705b00b9870c94d80374bb00a49b0062090047f00009db1550002a715c1530080730081ad0521af0531b10451a907e1a707d5cd0445bf0205b604205c00c0570823551aa05904646b03b46902b46702a47701f47c01c47a0b946e01075f04375d03475b03276b02477002176e0b876200f0aa0020ad02961a02e60e04c60c03f60a02720200520507420702820111c1ff11b1fd11a1fb1191ab0333560a21b300705b00b9870c94d00194ce0564cb01b4c20034bf0314bd0254bb00a2090040af0017f00009db1550009324264123fd0b00741453001071b11a971a1a85ca1a700093247b4263542040570820de0aa0020ad08361f0e05f40a74ce0564a50820af0017f00009db1550004263fd2050b00740020b10400ab0de0ad08360b08c61f0e05f40a720407341c1a63fc1296bc1a569c12c4250f542710341b04941314993302257708456c0a456b04d54c0e56c50726b31094ce0564bb00a4a50820af0017f00009db1550002a715c1530030730172f706a2f90692fb0512fd0682ff05430104b1b00081af,
0x12ad01815d03000701a00905c3f204193301d2040052030152010141ff0131fd0121fb01120702f6290385ea0090b00020ab00f76301046f0205be0530ad06073a0614460625971083560a24d80374c200349b0062090040af0017f00009db1550001af05d0350081ad0521a91511a71501b114f1af0535cd0445bf02005c03c47a0b947803576e0b876c02c15600e15505015304d56a06f47701f47c01c46e01041a02d76b02477002176200f6120260aa0020ad0b40b103861a05762805d2040484241bc43005e42204f00400d0030721590b56c41bb6c20af6bb0706b314b6d011d15b0392ad01800701a9330221ab0333560a21b30079870c94d80374d00194ce0564cc01e4cb01b4c20030af0017f00009db1550002a915c00802c1041ae0081a90bf1a70be5be0bc1ad0bb5c70c005600c05903c7160893000681b104b1ab0331b300705b00b9870c900093247b47947646f42315705c03c0c05c60bb05600c1ac00805903c1af06b71603a2fe0172fb0682f90542f70512fd0691a914e1a714d1b104b1ab0333030161b300705b00b9870c900093247646f30015705c06810e1ae0081ad1ba1b104b1ab0331b30079870c90002fd1a81a605c06910d1ae0081ad1b91ab0331b30079870c90002fb1b01a81a606810c1ae0081ad1b81ab0331b30079870c90002f91b01a81a605410b1ae0081ad1b71ab0331b30079870c90002f71b01a81a605106a2f60172f90692fb0512fd0682ff05430104b3030169870c90001b105c04b0172ff05430104b1b007e2f70a12f90a02fb03e2fd09f1ad10a1a90bf1a70be72209e72009d71c06c71409c5be0bc05600c05d07d3550e405904646b03b46902b46702a47701f48209b48009a47c01c47409946e01075f04375d03475b03276b02477609877409777002176809676200f0aa0020ad02961a02e60e04c60c03f60a02720200520702820111c1ff11b1fd11a1fb1190b104841308056307915600e15505015304d56a06f41a0829330223560a230301605b00b9870c94d60954d40944d00194cb01b4c80934c20034bf0314bd0254bb00a2090040af0017f00009db1550006ba6b242542320415c15a1580050480173010892ff03a7170c02fd10e2fb10d2f910c2f710b5c61041ae0081ab0333030161b30079870c90009324764233542041b01ac1a81a605707e0052030152010141ff0131fd0121fb0112050cf20702f5ea0090b00020ab0210ad06077101c73a06147d0444460625cc0525970bd1ac0081a907e1a707d1af0531b10455bf02076207b5b60421ab0333560a21b30079870c94d001949b0062090040af0017f00009db15500046f46641205d07d00e15707915507815304a5620804120749330220006b242541a20415c15a1580050820081ad0521af0531b10451a907e1a707d5cd0445bf0205b604205c00c05904646b03b46902b46702a47701f47c01c05707346e01075f04375d03475b03276b02477002176200f0aa0020ad02961a02e60e04c60c03f60a02720200520702820111c1ff11b1fd11a1fb1190b10481ab0333560a21b300705b00b9870c94d00194cb01b4c20034bf0314bd0254bb00a2090040af0017f00009db15500093242541a4122040740fa70e0f93000172fd10e2fb10d2f910c2f710b2ff06b1ae0081b110605d0201ad10a1a90bf1a70be5be0bc46e0101ab0333560a23030161b30079870c900093276341a2040570730172f706a2f90692fb0512fd0682ff05430104b1b00081af0671ad0661a90651a70645d506305800c05704846609248507f05d02f44605b2060052030152010141ff0131fd0121fb01162903860a0405ea0091ab0333030161b300705b00b9870c94d80374bb00a49b0062090047f00009db1550004254122040b10480722040734131496aa1b66a61b56a412d3fb14c69b1b415b0391590b541b0f49330226bb0706b314b0002a915c0080030720172f706a2f90692fb0512fd0682ff05430104b1b00081af0671ad0661a90651a70645d506305800c05704846609248507f05d02f44605b2060052030152010141ff0131fd0121fb01162903860a0405ea0090b00731ab0333030161b300705b00b9870c94d80374bb00a49b0062090047f00009db155000,
0x10a23030161b300705b00b9870c94d60954d40944d00194cb01b4c80934bf0314bd0254bb00a0af0017f00009db1550002ab20515c00802915462110f77101c47d06c71d07530006842909057909115600e15908e1550e915306d5730b65670ee5650e705600c05904647701f76b15342305761b0b446b03b75f0d04170a960f0eb46902b75d0cd41506e60d0e646702a75b0810ac0020ab03a40b1cb3fb14c6ab14a69b1ca0b10cf46e01015b03976203893301d05d0206c204e6b60aa6b40713560a205b00b9870c94d00194cb01b4bf0314bd0254bb00a0af0017f00009db1550002ab20515c00800303a05015400e1590d415709157809042810f6201c915304d56a04915b03900701a41a02d93301d6120264d00194c20037f00009db15500040a3fa20515c0ab00800303a0c05c60bb71603a1ac0081af06b2fe0172f90542f70512fd0691a914e1a714d3010752fb03e71c06c47c01c77015462110f42909057909115600e15908e1550e915306d5730b65670ee5650e705600c00200d0590460050ad47701f42305746b03b4170a946902b41506e46702a4130c276b15361b0b475f0d060f0eb75d0cd60d0e675b08160b0290ac0020b10095eb0413f303869313e2040371b104b15b03900701a05d0206c204e6b60aa6b40716b20ae9330220ab00f1ab0333560a23030161b300705b00b9870c94d00194cb01b4c20034bf0314bd0254bb00a49b0060af0017f00009db1550007622ab15c0080380b100400d00303d00701a5430869330220006923f315c0080380671ae0081ad0661a90651a70645d506305800c0570424761c848507f44605b62903861a1c72060052030152010141ff0131fd0121fb0115ea0090b00450ab00f1b104b1ab0331b300705b00b9870c94d80374cb01b4c200349b0062090047f00009db15500076220405c0371081ae0081ad0bd1a91c61a71c55960f15c61c41ab0331b30079870c90004774471b00570420052030152010141ff0131fd0121fb01120702f5ea0090b00452050423551c30ab00f76301046f02041a1065be0521b00081ad0441a90481a703c1af0351ab0333560a21b30079870c94c200349b0062090047f00009db1550002ab15c05d00802002760b0292020050ac00220702820111c1ff11b1fd11a1fb1193560a24bb00a2090040af0017f00009db1550002040b00aa0450425b704546702a4130c275b08160b0290ac0020b11521b00081ad0441a90481a703c1af0351ab0333560a21b30079870c94bb00a0af0017f00009db1550003542050aa05d0420425b704546702a4130c275b08160b0290ac0020ab02661302d0b11522040521570b756b1c200200d0051c13551053510d334d0ce34b0cb76207b6ba1c041b14f46e0c11b000815b03900701a1ad0441a90481a703c1af0359330221ab0333560a21b30079870c94c20034bb00a0af0017f00009db1550005be2ab15c05d00805200e15908d15304a56205f4120455b604246702a75b03260a0272020050aa00215508320702820111c1ff11b1fd11a1fb1190b10520ad0603531bf34f1be73a0614460625971bd1b00083f303d5430869330221ad0441a90481a703c1af0351ab0333560a21b30079870c94bb00a49b0062090040af0017f00009db15500035034c34a2ab20415c15a15605d0030520052030152010141ff0131fd0121fb01120702f5ea00949b0062090047f00009db15500035235034e34c34a2040b105d0520052030152010141ff0131fd0121fb01120702f2050cf5ea0090b00020ab02177101c47d0445cc05276207b46e0c15bf10a0ad06073a0614460625970bd3560a24d001949b0062090040af0017f00009db1550001ad05d0440052030152010141ff0131fd0121fb01120702f2050cf5ea0090b00020ab02177101c47d0445cc15176207b46e0c15bf0bf0ad06073a0614460625971483560a24d001949b0062090040af0017f00009db1550001a905d0480052030152010141ff0131fd0121fb01120702f2050cf5ea0090b00020ab02177101c47d0445cc15076207b46e0c15bf0be0ad06073a0614460625971473560a24d001949b0062090040af0017f00009db1550001a705d03c05e6d011d43105d00400d00303d543086,
0x11a70c62f70a156b0ff5c40c471409c71c06c5d00c572009d5d20c372209e41a07305600c1b104b05904647701f46b03b46902b46702a76b02475f04375d03475b03248209b48009a47c01c47409961a02e60e04c60c03f60a02777609877409777002176809676200f2020050aa04520500120702820111c1ff11b1fd11a1fb1190b100900800d15d0309330181ab0333560a23030161b300705b00b9870c94d60954d40944d00194cb01b4c80934c20034bf0314bd0254bb00a2090047f00009db15500005c00010215800e1550f21530a457510056f13d56d0e142405a41e13c41c0df15b1011570b756b0ff41a02d61c05561613b6140dd6120260aa0020ad07a5ea0ab0b10093f205800800d54308615d0309330184cc01e4c613a4c40db4c200349b0060af0017f00009db15500020500101076203746f07705d02f2060052030152010141ff0131fd0121fb01161307620505c5ea00900800d15d0309330183560a24c200349b0062090047f00009db1550000b10090052070772030152010141ff0131fd0121fb0116130765ea0090b001846e01076203720501d05d01a1b11d23560a24c200349b0062090047f00009db1550009330180441ac0081a90481a703c1af0351ab0331b30079870c90001b005d01a07c3000172ff06b1ae0081ad0c72fd09f2fb03e1a90c82f90a01a70c62f70a15c40c471409c71c06c5d00c572009d5d20c372209e05600c05904647701f46b03b46902b46702a48209b48009a47c01c47409976b02475f04375d03475b03277609877409777002176809661a02e60e04c60c03f60a0270aa04520200520501d1b104b20702820111c1ff11b1fd11a1fb1191ab0333560a23030161b300705b00b9870c94d60954d40944d00194cb01b4c80934bf0314bd0254bb00a2090047f00009db1550009330b005c01800d0031280051203f91263f512154812454411e5f10d85ed0d615200e1590ba15708f15505969812b0ac0020b10402a402360b08c15b0392ad0180070ca0ab02661302d20403a9330222ab0202a30292a902c41b01a2a70364130384c20034bb00a4a10d749d0d50af0017f00009db15500015c00800d01076203746f07705d02f2060052030152010141ff0131fd0121fb0116130765ea0090b004742507441b01a4130389330223560a24c200349b0062090047f00009db15500020415c00803a0806b31d100400d0071d000305f56304a15200e1590ba15708f1550592a402315b0392ad0189330222a30292a902c41b01a2a70362ab02000041315c00803806f00400d0030f456b04d6bb0e200701a15200e1590ba15708f1550592a402315b0392ad0189330222a902c2a30292a70362ab02000041b15c00801a0fb15800e1570f71550871530e315b0399330220002a315c0080291cf15800e15709115304d56a0495701ce57809015508300200d0050ad4201cd42807541308a3000177071112ff06b5b61101ae0081a70c62f70a11a90c82f90a02fb03e1ad0c72fd09f5d20c372209e5d00c572009d71c06c5c40c471409c41a07305600c05904647701f46b03b46902b46702a76b02475f04375d03475b03248209b48009a47c01c47409961a02e60e04c60c03f60a0277760987740977700217680962020050aa04520702820111c1ff11b1fd11a1fb1190b10383510d334d0ce34b0cb46e0107620372050291b104b05d0206b20ae15b03900701a9330221ab0333560a23030161b300705b00b9870c94d60954d40944d00194cb01b4c80934bf0314bd0254bb00a2090047f00009db1550002ab15c0080200052070772030152010141ff0131fd0121fb0116130765ea0094c200349b0062090047f00009db15500046f35034c34a2040b103808a3000177071112ff06b5b61101ae0081a90c82f90a02fb03e1ad0c72fd09f2f70a11a70c65d00c572009d71c06c5c40c471409c72209e5d20c305600c05904647701f46902b46b03b46702a48209b48009a47c01c47409976b02475d03475f04375b0327760987740977700217680960aa0020ad02961a05760c06e60e0a90b10cf60a0c242204f4140ef4161cc7620384120ad00400d00303a6c204e6b60aa6b40711b104b00701a05d0206b20ae93301d1ab033356,
0x11d31b001a05c00000800d15d03093301800000000e15908d15507815304a56214341308a3000177071112ff06b5b61101ae00815b1011570b71ad0c72fd09f2fb03e1a90c82f90a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4277141504 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4277141504) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4277141504 12 c_Sw_m5s3_4277141504 (by decide +kernel)

theorem lb_m5s3_4277141504 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4277141504 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4277141504 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4277141504

def f_2 (x : Fin 5 → Bool) : Bool := (4005560320 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4005560320

def f_3 (x : Fin 5 → Bool) : Bool := (4273995776 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4273995776

def f_1 (x : Fin 6 → Bool) : Bool := (18373824462555447296 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (28 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (22 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (22 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4005560320 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4005560320

def f_6 (x : Fin 5 → Bool) : Bool := (4277141504 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4277141504

def f_4 (x : Fin 6 → Bool) : Bool := (18373835457671725056 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (22 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340266788841795350168170196538656555008 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (41 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (44 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (41 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101114__k8

theorem PEqualNP.Outside.V_meta_101114__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266788841795350168170196538656555008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266788841795350168170196538656555008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101114__k8.upper, PEqualNP.Outside.V_meta_101114__k8.lower_0⟩
