import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99552__k8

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

def f_m5s3_4294836224 (x : Fin 5 → Bool) : Bool := (4294836224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294836224 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c91488573e1edd800c0e02ff7ebe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000030bbc00000000000000000000000000000000000000000000000b60051800000000000000000000a8a28000000001c68e00af8002d33994c66000003a9d34c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c53f9f4f678003e8000179000000000000000000000000000000000000000000000000000000000000000005a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000003440000000000000000000000000000000000000000001a000000000196000000000790032992c8000000000198002a0000000000000000d200004500000888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a50000000898000000000000000000000000000000000a6800000000448000000000000000000000000000011721c618c8f46a2d1200788010481401fd660000000000000000000000000000000000000000000000000002c2000000000000000000000000000000000000000000000000000000000049c000075b755c0000000000000000000000000000000000000000000000000000000000000015d0034ec0000000000000000000000047c009a6a0007600000000042209ad6800005e87a00000022a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174000000000000000000000000000000000000000000000000000000000000000000000000b98000000000000000000000000000000000005c8000000000000000002e200bbca1c2b258b816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e95a0000000000000000000000000000000000000000000014b002bd4c0000000000000002aeac2700094009d2a8de3200000006e36a88920000002934f6780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e80000000000000000000000000053800000000000000000138e44ca85c666088300e0a0900c3a04,
0x1000000000000000000000000000000000000000000000000000000000000000002d400000034a360000000000000000000000000008300000009e3b80000002fd52aa004e93c00ce000006c5e93000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000016f000000000000000000000000000000000000005b8000000000000000002da0000002a2297e975700000001ca0000000017c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000a400000000000000000000000000000000000000000000000000000000000000000001cc000000001b600000000000000000000ab00000a700000000017cdaa400385780000000900030a0000360000002f6000000000004bba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e0000000000000000000000000000000000000054000000000000000000000000000000200c1000000004d06a00001d8000000000000000000000000000000000000000000000000000000000000000016400000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000000000000000000000000000000000000000000028000000000000020a000008400000043a1909000004400000008f0d85c22080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8000000000628541e060000000000000000000000000000000000000000000000000000000000000000000002d6000000000004441a040000000000000000000000002d400000000000002fa02007380000000000000008000034538cde0b85b2d164b000000000000000000000000000000000000000000000000000000000005980000000000000000000000000000000000000000000000000000000000000000000002ec00000058c0000000000000000000000000000000000000000000000000000000000001300000004700000000000000000000000000f000d66a8013600a99580051281a80000188017800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000773b6ec00003404c2d160ac5c0000000000000000013b9ace26f3996800000000000000000000332e97b1182bf5eb69b28e462290c0000000000000000000000000000000000000000000000000361312c95caa524d6fb79ae94ae56eb493acd61240048a54000000000000092c92472290d128742a0a914ae62a950e50f63c403ea9babe508650300800007c040121c00001f6080684c0000128040023000000000000000000000000000003c000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000000000000000001d00000000000000000000000000005000000000000f7058000000000001e00003d86e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000018600003d4000000000000000000000000000000000000c800003d0000000000006300001e68500001e4057fbf1fc3f00000000000000eaa30000000000000000000000000000000000000000000000000000000058ad0000000000000000000000000000000000000000000000000000000000000000000027c0000002ddb800000000000000000000000000000000000000000000000000000000000000000004680000001d2ce0000000000000000000000000009600000002a4800000005580000000f120000000000ce391380000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a000000000000000000000000000000000000000000000000000000000000000000000000000000184cd0000000000000000000000000000000000006033000000000000000021c000000000000e7d0002f162300000780000000003f0000148000000000000000000000000000000000000000000000005940000000000000000000000000000000000000000000000000000000000000000000000000000002e80000000014000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294836224 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294836224

def c_Sw_m5s3_4294836224 : List ℕ := [0x115a01115906d15706c15304856202f0004122aa15c15400908d13915a0111531381571371551365651351591340080030031336930e12aa00b2a91322a71312a51302a312f0006b34153f32ac15c00600406506534b0bc34d0be34f0c03510c335312e35512d20612c9870463590649db0f10003560640d73000102fd12b2ff0972fb12a2f91292f712830300f9870460001b105c08b1271b00091af0e01a90df1b30089870460005973f21ac1aa1a608908a2fd0de2fb0dd2f70931ae0091b11261a90dc5c609f47603d76a09e0ac0020ab0db61b06b41b0da42305100200300501a4130c83560653550d934f08b35108d3530d834d08934b08500701293301e1b30089870464ca0333590640af0017f00009db0f10006b357256a2051ac1aa1a60b005c0570080850091b10971af04c2fe0103010c52f709a1a906a2fd0502fb04f2f906970a09d5b804e70809c46702146a02746802075b02675e02975c01d0aa0023560650ad0383550d934f08b35108d3530d834d08934b08560a03230300f1b30089870464be0134bc00a4bb00e3590640af0017f00009db0f10004132051ac1aa1a60b005c0570c81255b603c1ae0097060301b10d71b30089870460004664133011ac1aa1a81a605c0570c51242aa00b2a91232a71222a51212a312000901f2ad00754309b0009323f215b08e0102ff04c2f90d61ae0091a911f1b111e30103b41702e00200300511d54a11c00901f0070172fd0d52fb0d42f709a1ad0991ab0d31a703a56704d54309830300f1b300898704600093270b5bb3fa3f215705c08c0091b10971af04c2fe0102f911b1a90d25be11a30104b70e0d146e04a7621196130d030300f1b30089870464c20397f00009db0f100041a3572fc2fa2f62051ac1aa1a60ad05c05708a1183f21173540cf2040062071160b00020ad1152030c520108e1ff08c1fd08a1fb08849b0042090050af0017f00009db0f100073a5eb4460aa08800300509600902f00302e41106841303241606720400620301460e09560b0386090370ac0022070182010bd1ff0871fd0831fb0610b100d5670495630485600ce0ab0294be0134bb00e4b903649b0042090050af0017f00009db0f100075e5ea3571530060c71145b60cd05c0941a60091af0931ad0921ab0911a90901b300898704600046b4664482f71b00c60c960c0470aa0020ad0376081134bc00a4b90360af0017f00009db0f10002010b00bd0c860c0470aa0020ad0cc5f21124bc00a4a30630af0017f00009db0f10001ff0b00870c760c0470aa0020ad0cb5ee1114bc00a49f0620af0017f00009db0f10001fd0b00830ca60e08f0aa0020ad0376081104be0134b90360af0017f00009db0f10001fb0b00610062030141fb0ca2010c91ff0c81fd0c760b02660e08f60c0470aa0020ad06675a04635206535510f0b100d5eb0f335106134f08734d0bd34b0f235710e2070c620501e9320834be0134bc00a4bb00e49b0043590642090050af0017f00009db0f100098704601e2040062070c69320832030c520108e1ff08c1fd08a1fb0882090059db0f10009875eb0f300620108e2030251ff02b1fd02a1fb02d5ea00d0b00020ab01d75d10d35304675b10c0ad0c474a06134f08734d0bd34b0f22070c320508d4bc00a4ab0c249b0042090050af0017f00009db0f10009873510610061ff08c20302520102c1fd02a1fb02d5ea00d0b00020ab01d75d10b35304675b10a35106174b1090ad0c174208734d0bd34b0f22070c020508b4bc00a4a306349b0042090050af0017f00009db0f100098734f0870061fd08a20302520102c1ff02b1fb02d5ea00d0b00020ab01d75d10835304675b10735106174b10634f0877431050ad0bf73e0bd34b0f22070be2050894bc00a49f06249b0042090050af0017f00009db0f100098734d0bd0061fb08820302520102c1ff02b1fd02a5ea00d0b00020ab02975f10435304675b10335106174b10234f08774310134d0bd73f1000ad08673c0ff2070bc2050854be01349d08449b0042090050af0017f00009db0f100098734b0f20fe7ee0fd4460fc7ed0fb05a0fa7f100449a0f93f20170060249320839860f80ae0f77f30f67eb0f57e90f47e70f37e50f27e30f10009db0f1,
0x15ea04200503f3f204469309b5430973000102ad00715d00c0070122ff0432fd0562fb07b2f907a2f70eb0ad01693301e30300f98704649b0040af0017f00009db0f100073b6e720503703644703700005703608b1b008d05d1501ad0b11ab0b01a70af5960e400044705703708505d0285970891a70ad5c609f1ad0411ab0405b804e6b20152aa00b2a90e92a70e847603d76a09e46802075c0aa6b10e761b06b60d07842305141502300200300514f56014e54614d4110683f714c2a50542a305357307956b0ae56503100901f15401154309715b08e2ad00715d00c0070123f304293301e20400620301460b0386090375ef0cb2070182010bd1ff0871fd0831fb0610b100d5eb0880ac0980ab04c15307615708c15908a73b0523560644ca0334bc00a4bb00e4b903649f06249b0042090057f00009db0f100044605703614b2a400b2ab0156b308505d0285970891ad0995ba0761ab0ea1a70ad5c609f47603d76a09e2a90e92a70e861b06b6b10e742305100200300509646a02775e0c75600ce2a30712ad00700701700902f41106893301e3f30424130322040062070182010bd1ff0871fd0831fb0612030140b100d60b0386090375eb0880ac09873b0520ab04c5730ac56b0a55630483560644ca0334bb00e4b903649b0042090057f00009db0f10004461530570760c62f608a2fd0502fb04f70809c1b108b05d0285970891a703a5ba07646a02775e09541b0da56b14a1ad0411ab0405b804e46802075c0aa60f06760d07841702e41502300200300501a6b20152aa0be00701700902f93301e3f30424130322040062070182010bd1ff0871fd0831fb0614670212030144490e60b100d75b06660b03873d0865eb0880ac09873b0520ab04c5670ab5650a956306d3560644be0134bc00a4bb00e49d08449b0042090057f00009db0f100044615905708a08c70a09d3fb1495f30cc05d0285970891a703a1ad0411ab0405ba0765b804e46a02746802075e09575c0aa60f06760d07841702e41502300200300509656014800701700902f41106893301e3f30424130322040062070182010bd1ff0871fd0831fb0612030140b100d60b0386090375eb0880ac09873b0520ab04c56704d56506e56306c3560644be0134bc00a4bb00e4b90364a306349b0042090057f00009db0f100044615705708c0111530491590a915706e15503156602e56402300200300901f15b08e5430970050bc3f306515d00c00701241603b41a04b4140559330a83000102ff04c4130932f709a1ae0091b108b05d0775d414770e0d11a703a1ad0411ab0401a906a2fd0502fb04f2f906970a09d5ba0765b804e70809c48407546e04a46a02746802077807476207375e02975c01d35606430300f1b30089870464d80224c20394be0134bc00a7f00009db0f10000ab05704c1462a600b2a90706b406f2a50542a30535650311540111530c01570bc1590be00901f54309715b08e2ad00715d00c9330240070172ab0153f30656b301a00041b4174154120050bc1452a400b2a71442a90a76ba0726b60a62ad0072a307156b0a556704900093241b4172aa1530080050c01432a800b2a71422a51412a31402ad0070009322aa1590080be0702a800b2ad0076b406f2a30e52a50a42a70a356506e0009324152aa1570080050bc06500503f69309b5430972ad00715d00c93302400713f0004154123f30650e12aa00b2a913e2a713d2a513c2a313b0006932ac09b0062070182010bd1ff0871fd0831fb0612050322030140b103e60b0266280a20aa0980ad06675a0214660c53000102fd0de2fb0dd2f90d62f70932ff04c4470e41ae00959708d1b108b35606430300f1b30089870464d80224bb00e2090057f00009db0f10004131ac1aa1a81a605c0570930885ea00d73b0520b000235606449b0040af0017f00009db0f10004460ac0aa09809b15a0111590e31570981530e21550a000054315c0970e01ae0091a90df1b30089870460005971b01ac1aa1a608d08d2ab0156b30650004154123f32ac15c00600406500300902f0030345630a15430a015408d0004123f32aa15c00600408d01115b09b1590e31570981530e254203400200300908d0004123f32aa15c15400600408d13a,
0x101a6ba0720040030030232a50542a305357307956b0ae5650311540111530434220ba7160b95c70dc41a04b70e0b45bf0d21a80091ad02f15703715903800901f54309715b08e2ad00715d00c9330240070174140554130301af03c3f30b870805e7070355b705d6e70b747603d46e04a4680201a70b344700d05801c1b108b76a0b676207375c01d0570363560641b300805b01b9870464ca0334c20394bc00a7f00009db0f10005b84663011aa0ab05c02f0a556a0726bb0b52a800b2ab0152a70602a50ee6b301a6c205f0040030030512ad0070070122a30715730ac00093242341b4121530080430a956402300200300501a6b20150070122aa0be0009324154121590080380e52a200b2ab0152a90706b301a6b406f00400300302356506e2ad0070070122a70a32a50a40009324154121570080370111550311590ab15704d15304956402356602e0020030050bc41a04b70e0b45bf15c41603b70a0825bb09915d00c93302400701746e04a46a0273f306576207375e0293560644c20394be0137f00009db0f10004154123011ad15a0ab05900802f07c20600662903e20302520102c1ff02b1fd02a1fb02d0b00020ab0455ea00d3f20442050373000102ff04348407d6e605c2fd15b2fb15a2f91592f70925d40805b90415970b11ac04e1a702f1ab0380ad01635305b35105a34f05934d05834b05705801c73a01905703635606430300f05b01b9870464d802249b0042090050af0017f00009db0f100044705c00d07c20600662903e20302520102c1ff02b1fd02a1fb02d0b00020ab0455ea00d3f20443000102fd0562fb1582f91572050372ff0430ad01635305b35105a34f05934d05834b05748407d6e605c05801c73a0192f70915d407f5b90405970b005703635606430300f05b01b9870464d802249b0042090050af0017f00009db0f10004471ab05c03803070703541206546702141405575b02670805e60a01446802020200675c01d2070180aa0022010bd1ff0871fd0831fb0610b100d0ad01673a0193560644bc00a4bb00e49b0042090050af0017f00009db0f10005ea5b84473f330120405900d15615a01115906d15706c15304856202f56715500800300303400503f69309b5430972ad00715d00c0070129330a841303070703546702141603b75b02670a08260a01446a02720200675e0292070180aa0022010bd1ff0871fd0831fb0610b100d5eb03815504c3f20443000102fb07b2f907a4681542050372ff0432fd0560ad0166e605c73a01905801c2f70945bb03a5b80b35970af05703635606430300f05b01b9870464be0134bb00e49b0042090050af0017f00009db0f10004471a705c02f0091af0811a907e5d507d48507c20600662903e20302520102c1ff02b1fd02a1fb02d0b00020ab0455ea04e2050376e605c0ad01635305b35105a34f05934d05834b05759708d73a01905801c1b108b0570363560641b300805b01b9870464d802249b0042090050af0017f00009db0f10004471ac1aa1a605c04e0654130303f204441405530001070805e2f70905b906a1a80091af03c5b705d70703546702175b02660a0142020064680202050372ff0432fd0562fb07b2f907a75c01d6e605c0aa00259708d0ad0162070182010bd1ff0871fd0831fb06105801c1b108b73a0190b100d05703635606430300f1b300805b01b9870464bc00a4bb00e49b0042090050af0017f00009db0f10005ea4471ac1aa1a605c04e01460b0262020060aa0022070182010bd1ff0871fd0831fb0610b100d5eb03846815370815241415175a02146603570603041202f00800300503f69309b2ad0070070120030349330a83f20443000102f70eb5430a02050370ad01673a0192ff0432fd0562fb07b2f907a5650315630a135606430300f9870464bb00e49b0042090050af0017f00009db0f10006e744715505904c0091af0811ad0801ab07f1a907e1a70b25d507d05801c1b108b05d0ed48507c20600662903e20302520102c1ff02b1fd02a1fb02d0b00020ad01635305b35105a34f05934d05834b0570ab0450570361b300805b01b9870464d802249b0042090050af0017f00009db0f100073b5eb4692040380020b10ec0ab045008003003034,
0x117f2a717e2a517d2a317c6d117b00400300317a5630094121795b60cd4310f04670215d507775b02648407560a0147780742020060aa0022070182010bd1ff0871fd0831fb0610b10101b001220500800901f5430972ad00715d00c9330240070173f300f0ad01673a01944602859700d05c00a3560644d80224bb00e49b0042090050af0017f00009db0f100000001115906d15706c1550a115304815b08e15d00c9330240070173f300f0005630090091b10f04301781af0811ad0801ab07f1a907e1a70b26280a25d50774840757780740aa0020b10cf3551773f300f0ad01673a01944602859700d05c00a3560641b30089870464d802249b0040af0017f00009db0f10002050080ec00800f0b00020ab04593301e5ea0422040121b11760ad01673a01944602859700d05c00a35606449b0040af0017f00009db0f10003f300f0091af0811ad0801ab07f1a907e1a70b25d50774840757780740aa0020b10100ad01673a01944602859700d05c00a3560641b30089870464d802249b0040af0017f00009db0f10002041b00120ed20600620302520102c1ff02b1fd02a1fb02d35305b35105a34f05934d05834b05773a01944602859700d05c00a3560642090059db0f10002040b101003f00400300303469309b0070125430972ad00715d00c0009323f300800f00d1ad0b11ab0b01a70af00059700d17500800300503f00303469309b5430972ad00715d00c0070129331743f20891b008d05c00a0005971ac1aa1a600d1731ac0091ab1721a91711a71701af03c5a716f59f16e59b16d59916c5b705d45716b44f16a44b1694490e646702175b06674b0c47430c173f0bf73d0860ac0980ab00a44700d05801c1b108b0570363560641b300805b01b9870464bb00e4ab0c24a306349f06249d0847f00009db0f100005c00a04415302e00901f15b08e3f306541303242a16842206b41a0d041606741407854309715d00c93301e2040062070182010bd1ff0871fd0831fb0610b103e20301460b02675a02146600f62216761a0db61216660e08f60c0476280a23560644d80224d20ef4ca0334c20394be0134bc00a4bb00e2090057f00009db0f10000ab05c00a0153000107160b970a0822f70915c70ea5bb0d32fd0502fb04f2f90691aa02f70805e5b904047603d46a0274680201a703a2ff0bb6e70b776a0b675e02975c01d7070351af03c5b705d44700d05801c1b108b05703635606430300f05b01b9870464ca0334be0134bc00a7f00009db0f10004660ab05c00f0702a800b2a70602ab0156b406f6c205f6b301a0040030030232a50542a305357307956503115401115703715903815302e41303041405500901f54309715b08e2ad00715d00c9330240070173f30b841603b4220ba00071770b7097066e63010150a72a800b2a50ee6b60a62a70602ab0156c205f6b301a00400300302e2a30715730ac5670492ad00700701200093242341741215300802e0411ac0091ab0401a906a1b30089870460005b91b01ae1a60400ab15801115704d56602e00200300504e41504415304315504c42a16541a04b71e16470e0b447e16346e04a00901f54309715b08e15d00c93302400701741603b4130304220ba3f30b83000102f91622fd0d52fb0d47721617620732f70945cf1607160b95c70ad5bf15f70a0825bb03a47603d46a0276e70b776a0b675e0292ff0bb44700d05801c05703635606430300f05b01b9870464d20ef4ca0334c20394be0137f00009db0f10007061a70ab05c03a0a32a600b2a50a42a315e2a90a76b60a656704d1560111590be6b515d2ab0152ad00715d00c6b301a00093241741441215a15415200800504e0b56ba0722a800b2a70602ab0156c205f6b301a00400300305156b0ae2ad0070070122a50542a305357307900093242341b41215500804c0bc00400300302356503115401115d00c00701215703715903800093242b41b41741541215a1520080440921ac0091a90902f601030102f1a70b32fd0502fb04f2f906970805e2ff0bb1af03c4680207070355b705d75c01d05801c1b108b05703635606430300f1b300805b01b9870464bc00a7f00009db0f10005b84661aa0ab05c02f00b2a70602ab0152a90b56c205f6b3,
0x100b2ab1802a9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294836224 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294836224) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294836224 12 c_Sw_m5s3_4294836224 (by decide +kernel)

theorem lb_m5s3_4294836224 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294836224 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294836224 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294836224

def f_m5s3_4294901744 (x : Fin 5 → Bool) : Bool := (4294901744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294901744 : List ℕ := [0x1000000000004ec0000000000000000000000000015ce1003800000620000000004e80000000000000004e4000031800000000000000020b008a5b26168b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000641d4ce66b4000ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124000000000004b800000000000000000000000000000000000002d800000000000000000000000000000005a80000800000000808019b72b8dc0000000000013700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d400744f000000094802a489001489600000000000638005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002500055958000039d1286000000000caa10000000000000000000000000000000000000029c00000000000000024e005d2f4009000000000000001ee000000000000000000007d000000000094000000001780000000000012000012518a204e2311084400095800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000558000000289b60000000000000000000000000000000000000000000000000000000000000000000000000000000008a2f000000000001023b16134000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab800d8a1420015a00000000000000000000000000000000000000000000000000029e00000017eb451ac0da00000000000002be7a0000000000000000000000000000000000a000003bcfc9f3e9f0d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292000032ec15f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3595e800003f8000000000000000000000000000000000000000000001da000000000007b0000000003e00000a3b0a8d4524001267ab258c8ed40e8ac120b1b80c0c1e,
0x1aa80000006c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000570000001595bb74000018001ae004694c000000000705500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6dc0037c00d8000008c0000000000000000000000000000000000000000000000000002a00000002b08b0020c00da000007e000000000c5594f80000000000000000000000000000000001ecbf5c00000000e87230840000354d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4000017648ddc000000124000000000c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ec0000003f5820000001fe0000001f800000000000000000000000000000000000000000000000000000000005b5dc00b08000000618000000000000000b4be40000000000000000017c0000000002a87b300000002700000004e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000793a400f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000008c0000000aa04c0153004740000000005c0000002420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001523a002b000008b8000000000000000000000000000000000000000000000000000a8800014c000000000000017036002e6411c0045a28002700000000000001150000000000000000000000000001980000000000000008980022eb5d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188015d0000000005b10c004f59b9c00004d800b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f00000000000000000000000005be614a978000000005b80000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc0000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000167760000000000000000000000000000000000000000000000000000000000000a0800000000000000000000000000000000000000000000000000000000000093002e600002a80000000000000000025b2e411700000005d6e902910000000000000000000001b2392349a0cf670d0000000000000068c6800008dc640000000000000000000000000000000000d548a55429d4c875aa18e2e672a14e0e4379b9c6b171378000000000000064a592a943ca6932983c5ac0077001d98d1e4ec7c302f0042888d30400800008487014050000218260a05ec40086804013100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b000000000000000000000000000000000000000000000000000000000000000000e4000000000000008000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000010800000008e000000000000000000000000000a58000000000020e15000020d05000007a0000000001900002080f000020604884462400000000000000026b340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000001d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e0000001330035800001400000002e9c8000000000521f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001840000001a0c00000000000000000008f00000000000000000000534000000000000000000fe00001440000000f0000000000004aaf56800000000000000006c0000000000000000c8355b0000000078580025329b000012c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294901744 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294901744

def c_Sw_m5s3_4294901744 : List ℕ := [0x10003001b10a300a1a90af1af06b1a70ac1ad0891ab05d59e03e5a60455ba0b605600505d0cf1b10ce4841374301360590412ff0442f70582fd04e2fb0b22f90e66e60407080b53000d344701073b13577813462813346a03f75e13246801241408845603944e03575c05c60c07174a06774203b0aa0020b10a90ad1313f20872040082070cd2030262010221ff0211fd0201fb01f35609c1b300905b0049870434d81304be0384bc00f4aa0154a201449b0032090070af0017f00009db1020005eb3540a901c2ff0a32fd0a42fb0a72f90a62f70a51b00d330301b98704300046945744f4463000d300a1af07d1ad09e1ab07c1a907b1a706959600d05c0d21b300998704300046945744f4463001b00d301c2ff0862fd0b42fb0852f90702f70e51ae00a1ab0d21a70d01ad0ad1a90d130301b1b300998704300046945744f3001b005c0d20ad6ee0820580052fe01c05703e2fd0e42fb0842f906f2f70e359f0b330301b05b00498704300044f3001ad05c0ad12f6f60de2fe01c2fd04e70802f0580050570452fb06e2f906d2f70e25b902b5a708330301b05b0049870430004694573001ab05c0d20ab4030aa3540a92040082070cd2030262010221ff0211fd0201fb01f5fb07f5ea0060b00020ab05c75d01246902f7090b22fa01c2fd0e00ad04974004d2ff0ad44c0b16ee08205800505703e74a0a82f90b02f70e15b904c59f0af59c0ae35609c30301b05b0049870434bc00f4aa0154a103c49b0032090070af0017f00009db10200045744f3001a905c0d112e2fa01c2ff0ad2fd0e02f90df6f60de6ee08205800505703e2f70dd5a70ac59f06c30301b05b00498704300045744f3001a705c0d00ab4030aa3540a92040082070cd2030262010221ff0211fd0201fb01f5fb07f5ea0060b00020ab05c0ad01175d01274a0a873a0104690dc4560db44600d5b80805a706b59707d1ae00a1ab12d1ad12c1a705b1a908135609c1b30099870434bc00f4aa01549b0032090070af0017f00009db1020002fe2fc2fa2f82f61b005d0cf12b5d412a05c0349870430004854313011b10ce01c3010342fb0a72f90a62f70a52fd0a42ff0a31b000a1ab0a21a90a11a70da1ad0a01af08059f0d95c50d85a70d75b90d60580050570cd47512946912845712744f12605d12544612461909f60d0d55fb07f5f307e0b000c35609c30301b1b300905b0049870434c806a4bc00f4aa0154a20147f00009db1020005eb2070cd0341b000a30001c1af07d1ad09e1ab07c1a907b1a70692ff0442fd05a2fb04b2f90592f70585960686e60d430301b1b300998704300044705c0570cd0d334d0ce34f0cf3510d135312335512234b0cd2061219870433590d29db10200035609c0082030262010221ff0211fd0201fb01f5ea0060b00020ad02875a1200ab03b74311f3520d335511e3510d034f10534d10434b10335711d20709c2050179320434bb00b4a201449b0033590d22090070af0017f00009db1020009870430082010221ff0211fd0201fb01f5ea0060b01062030d02050179320432070d149b0032090077f00009db1020009873510d011c75c02760d04a1fe0081fd0241fb0235ef01a5ed0190ac0020ab03b74311b20111a2050172030d020709c9320434bc00f4a201449f01849d00e2090070af0017f00009db1020009873510b01060081ff09d1fd0241fb02360e03d5ef01a5ed0190ac0020b10065eb10520311920111875f1170ab06774b1162050179320432070cf4be0384aa01549f01849d00e49b0032090070af0017f00009db10200098734f10501720400820709c9320432030262010221ff0211fd0201fb01f2090079db1020009875eb34f1050082030262010221ff0211fd0201fb01f5ea0060b00020ab03b7431150ad0497401142050179320432070ce4a20144a103c49b0032090070af0017f00009db10200098734d1040082030262010221ff0211fd0201fb01f5ea0060b00020ab03b7431130ad03173c1122050179320432070cd4a201449d00e49b0032090070af0017f00009db10200098734b1031117ed1107ef10f3f210e44610d00610c05a10b7f100349a10a9320439861090ae1087e71077f31067eb1057e91047e51037e31020009db102,
0x149d00e2090070af0017f00009db1020007086f66f42fe2fa2f82f62041b00b00ac0082010731ff09d60e03d75f03f46b0b60560050590af20302c1fd0241fb02360b01e5ef01a5ed0190ac0020ab08220700c5bb08935609c05b0049870434be0384bb00b49f01849d00e2090070af0017f00009db1020007086f66f42041ad0b005c0af00820302c1fd0241fb0232010511ff04a60b01e5ef01a5ed01960c0270ac00275d0120ab08246902f20700c5b903a35609c4bc00f4bb00b49f01849d00e2090070af0017f00009db1020007086f42041ad0b00590af0082010511ff04a20302c1fd0241fb02360c02760b01e5ef01a5ed01975d0120ac00246902f0ab08205800520700c0570a65b902b35609c05b0049870434bc00f4bb00b49f01849d00e2090070af0017f00009db1020007086f62041ab0b005c0ac14856614715203615b14615714515514400201d0050bd0005454173f415c1580080060a700820302c1fd0241fb0232010511ff07260b01e5ef01a5ed01960c0275fa0600ac00275d01274b0390ab08246905245704520700c5b902b5a708335609c4bc00f4bb00b4aa01549f01849d00e2090070af0017f00009db1020002041ab0b00570a60082010511ff04a60c02775d0124690520560050590b120302c44d04d1fd0241fb02360b01e7410495ef01a5ed0190ac0020ab08220700c05d0815b904c59c0ae35609c05b0049870434bc00f4bb00b4a103c49f01849d00e2090070af0017f00009db1020002f82041a90b00870ac5a604545603974a0605fb0721fe00820108f5f205074303544f03e59f06c05600505905e20302c1fd0244490321fb02360b01e5ef01a73d0315ed0190ac0020ab08220700c05d05b59804f35609c05b0049870434bb00b4aa0154a201449f01849d00e2090070af0017f00009db1020002f62041a70b006c1431fc0081fb1422031412010511ff07260c0715fa05f5f808e4bc00f4aa0154a808d2090077f00009db1020002062040ab08201d0030ed0050bd00902954b0ec54404754304615203615514015913f15b13e3fa0bc3f50bb5f20505ed0190ac0020ab03b74303544f03e3f30300b10061570eb15d01300701659f06c5eb06f9330171b10a335609c4a201449d00e49b0030af0017f00009db10200073a3002051a70570700ba3f20873540a900073a5eb20506f00a1a907b1a705b59600d05c0821af0701ad06f1ab06d4470a62f70a51b30099870430002f91b006d0873f30ba2040082070cd3540a92030262010221ff0211fd0201fb01f5ea0060b00020ad04974004d44c13d0ab05c75d01246908c05600505908259c13c7090e66fa13b6f213a6ef0df6ec1396ea1381a600a1a90b073b0ea1af0701ad06f1ab06d4470a635609c1b300905b0049870434bc00f4a103c49b0032090070af0017f00009db1020002f91b005c0820873f30ba2040082070cd3540a92030262010221ff0211fd0201fb01f5ea0060b00020ab03b74303544f0820ad03173c03244805e59f06c59804f35609c4a201449d00e49b0032090070af0017f00009db10200073a6fb6f36ee6eb1a705908206959608b1a600a0580051a90b005d0a60570d41af0701ad06f1ab06d6e705973a01035609c1b300905b0049870430004472f91b00a60b93fa0b82040082070cd3540a92030262010221ff0211fd0201fb01f5f307e5ea0060b00020ab0e97690e87420b744e08a59f0af4750e75c40a11a800a1a705b2f70a51af0701ad06f1ab06d0ad01135609c1b30099870434c806a4a201449b0032090070af0017f00009db10200073b2f91b005d0a60b93fa0b82040082070cd3540a92030262010221ff0211fd0201fb01f5f307e5ea0060b00020ad0110ab0e97420b773a0107690e844e08a44600d4750e705c0dd5c40da59f06c5970691a600a1af0e51ad0e31ab0e21a90e135609c1b30099870434c806a4a201449b0032090070af0017f00009db1020002f71b00a500a1a70d01a90d11ab06e05d0a41b10a31af0851ad0841b300998704300045744f4463002fb2f82f60a407c1aa00a1af0851ad08459600d1a90811a705b1b30099870430004462fb2f82f61b005d0a40a32fe01c2fd0a42fb0a72f90a62f70a530301b987043,
0x15f115d46702d75b0285ed0190ac0020ab03b5530f354b0ec5480f50090293f303005d00d5eb0a92f906d2f70a559706915d0130070163550330b106a1b106f44705b93301754404754304635609c30301b1b300905b0049870434be0384bb00b4aa0154a20144a103c49d00e0af0017f00009db10200020515815303b0b605600505905670b15c05d00d5bb05d5970691aa00a1b106f44705b1af0b41b300905b00498704300046b44f2fd2051ac1a81a605c15b44903273d15a59804f1a600a1af06b1ad03a1ab02b1a904c5a60455b80520560050590c444d04d7411596e80625ec0bb3f40686ec0c33000d346801275c05c45603974a06744e03574203b5f00f63f80c200401d0090293f303005d00d0030c05eb0a95970690070161590c14020553550330b106a1b106f44705b9330175480f55440475430465fa05f35609c1b300905b0049870434bc00f4aa0154a20144a103c49d00e7f00009db1020005522051530ab03b0ae59d0b11a800a1ad0891ab05d1a704f1af0535ba05659905e5b705405800505715846a03f46702d44d04d44903275e03d75b02874104973d0310ac0020ab05f5fb0554030c000201d0050bd70b06160f0f44170a70090293f303005d00d5eb0a959706915d0130070163550330b106a1b106f44705b5530f354404754304693302e35609c1b300905b0049870434be0384bb00b4aa0154a103c49d00e0af0017f00009db1020003f43012051581530680bf6e608b3000d205800505d07c1a705b1a907b05706846801245603944e0353f303075c05c74a06774203b5eb0a90aa0023550335970690ad0110b106a1b106f73a01035609c05b0049870434bc00f4aa0154a201449b0030af0017f00009db10200044720505b0a01ac00a1af0801ab0a25a70f25b90dc59f1571b300998704300046945744f1b01a81a605d07c1565a70f245603940205574a0675fa05f0aa0020ad01173a0104460af3f30305eb0a93550330b106a05c0343000a335609c9870434aa01549b0030af0017f00009db1020002051b106f1555c415405c0343000a31b007c4750f14691534570a844f0b77690f075d15274b0ab7430b84460ea4210ef4151514030aa3fb0b973a06f61909f60d0d55fb07f5f307e3540a95ea00635609c9870434c806a4bc00f4aa0154a201449b0037f00009db1020002050b106a0d605800505d08a5b808059f0be1ae00a1ab07c1ad07d0570681a705b5970691a907b1b300905b00498704300046845644e4471b007c0d705800505d08a5a60a059f0b305b00498704300045644e1ad05607d0db05c0050590d95a708359e0a205b00498704300045644e1ab05607c0d84750f17690f04210ef61909f0b00333540a95ea03020407b3f20bf30001c2ff0442fd05a2fb04b6e608b05800505d0815c40a105706873a0102f906d2f70a559706935609c30301b05b0049870434c806a7f00009db1020004471b01a907b0082070cd2030262010221ff0211fd0201fb01f5ea0060b008749b0032090077f00009db10200073b2f82041a907b0082070cd2030262010221ff0211fd0201fb01f5ea0060b006c20507b74415045014f3f20bf30001c2ff0442fd05a2fb04b6e608b05800505d05b5a014e0570682f906d2f70a559706935609c30301b05b00498704349b0032090077f00009db1020004471b01a705b14d5f514c3fc14b0b00333540a95ea0304a414a7f00009db1020007453f320507b07d1ae00a1ad09e1ab07c1a907b1a70691b30099870430005971b00690ee59600d05c0349870430004463f23011b10af0082070cd2030262010221ff0211fd0201fb01f5ea0060b00ac49b0032090077f00009db1020007086f66f43f23012fe2fa2f82f62040ac00d5970ee05c0341b00ac44701073b0110ac0020ab08220700c35609c98704349b0030af0017f00009db1020007086f66f43f23012fe2fa2f82f62040b00ac00820108f1ff0725f20505fa06074303574b03944f03e4570450560050590545b60535a706b59f0be1ae00a1ab0ac1ad0af05d0cf2fd14920302c46702d1fd0241fb02360b01e75b0285ef01a5ed0190ac0020ab0821a90871a706c20700c35609c1b300905b0049870434bb00b4aa0154a201449f018,
0x19db1020005eb01f08e5f90c90aa0020ad01e60a0c64010fe4120636b20646a10962aa02a00401d2a90990090293f30305eb0a95510fd3550330b106a00304841404c2a70982a50972a30772ad02500701693302e3000175650ca54307915803b4bb00b4a808d0af0017f00009db1020002050170020ad01e0ab08e60a0c65f90c94120634010fe6b20646a10962aa02a00401d2a90992a70982a50972a30772ad0250070169330170090293f30305eb0a90030485650ca5510fd5430793550330b106a41404c15803b4bb00b4a808d0af0017f00009db1020003002050170361570761550752a202a2a90742a70662a50656b409000401d00304800902956505c54306815303b15b07b2ab0553f30305eb0a92ad02515d0130070163550330b106a41404c9330179db10200020515803b04c1a800a1a70701af0861ad03a1ab02b5b80520560050590377060572fe01c2fb0b23010422fd04e70804f46801246702d75c02775b02873b0110ac0020ab07105d00d2f906d2f70a55970691b106f44705b60d0880b106a35609c30301b1b300905b0049870434bc00f4bb00b49b0030af0017f00009db10200041420504c04f59905e1a600a1ad03a1ab02b1a904c1af0535b802f5b705405800505708c46801246702d44903205d00d75c02775b02873d0315970690ac0020b106a1b106f44705b0ab07135609c1b300905b0049870434bc00f4bb00b49d00e0af0017f00009db10200070860c20504f00a1ad03a1ab02b1a904c1af0531a704f5b802f5b705459905e05800505708c7090423000d344e0357420505f30bc45603974a0605fb0553fb16c46801246702d44903275c02775b02873d0310ac0020ab08e60d0885f90c94150484030fc4010fb00205f69b16b05d00d56505c59706915d0130b106a1b106f44705b93301715b07b15303b6a30916a109635609c1b300905b0049870434bc00f4bb00b4aa0154a808d4a201449d00e0af0017f00009db1020002ab2051580550290080c83f30302aa02a5eb0a92a90952a70942a50932a30782ad0253550330b106a9330175430929db10200020515b07b00a1ad03a1ab02b1a904c1af0531a704f5b802f5b705459905e05800505708c70904230007b2a802a2a716a1560361550f72a51695470f86971683f70f92a316746801246702d44903275c02775b0285ef01a73d0310ac0020ab07160d0884150902ab0c76b505f00401d0090293f303005d00d56505c5430685eb0a95970692ad02515d0130070163550330b106a1b106f44705b93301715303b35609c1b300905b0049870434bc00f4bb00b49f01849d00e0af0017f00009db10200020515a15800205f0525b903a0560051ac00a0590371af0867060572fe01c2fd07d2fb07c1ab07b1a70eb1a916605d00d2f906d2f70a559706944705b9330171b10a330301b1b300905b0049870430004694663002a920515700507b0b41ae00a1ad0e405d00d5970691b106f44705b1b30099870430002fd2051aa1a81a607d0851ae00a1ad0841b30099870430002fb1b01aa1a81a607c01c2fd04e2ff05770802f7070370580052fb06e05d00d2f906d2f70a55970690570521b106f44705b5b902b30301b05b0049870430004694663002a92051ab15700507b05f5fb0554030fa5531650aa0020ad01e60a0c64120636b20646a30912aa02a2a307615603615507b2ad02515d01315303b0b106a9330172a90742a70662a50654bb00b4aa0150af0017f00009db1020006b520515a15800505f1645520fa4020555fa05f0aa0026a30910ad01a2aa02a5ee0f92a30752ad0253f60f80b106a9330172a90742a70662a50655460f74aa01549f0180af0017f00009db1020006b520515500507b16315603615516200054315c15a1581520680361530c515b07815907715707615507515d0139331610091605490c22a202a2a90742a70662a50652ab0646b40906b30630005644154123f82ac00506715f15603615515e00056515c15a15815205c0835a60450560051aa00a0590371af0867060572fe01c2fd05c1ad0ad1a70d02fb0a41a90d145603974a0605fb0554030c044e0357420505f30bc3fb0ed46a03f75e03d60f0f430106800201d0050c23f90f64170a73f50bb,
0x14153012aa1580080390a741606170a05646a03f75e03d60f0732000083f50621ff0266e907a0580050570a65bb05d5b902b05d00d1aa0225970691b10af3f309b00201d0050391590c15440476930352a30c52ad02515d01300701693302e54304620302c1fd0244490321fb02344701060b01e5ef01a73d0315ed01973b0110ac0020ab08220700c0b10065eb01f20501735609c05b0049870434be0384bb00b49f01849d00e49b0032090070af0017f00009db1020004153012aa15300803903f46b05675e03d70b06160f0734170a72000083f50621ff0266e907a0580050570a65bb05d5b902b05d00d1aa02259706915d0130070161b10af00902993302e1590c13f30cb20302c1fd0244490321fb02344701060b01e5ef01a73d0315ed01973b0110ac0020ab08220700c0b10065eb01f20501735609c05b0049870434be0384bb00b49f01849d00e49b0032090070af0017f00009db1020006925455423010050391712a802a2a71702a516f0006932ac2aa2a20350952a802a2a70942a50932a30782ad0250009322aa15b0330512000081ff04a20302c1fd0241fb02360b01e5ef01a5ed0190ac0020ab08220700c0b10065eb01f20501735609c4bb00b49f01849d00e49b0032090070af0017f00009db10200060d03002a2a90952a70942a50932a307815a05c5640223f90c31530475450a70090202ab01541606141404270a05670802f46a03f46801275e03d75c02760f07360d0512000081ff0265bb0896ed0c45b903a1ac00a1af05341309a3f50623f30405b70547070371590216e907a6e70412fb07c0580052ad02515d0130070161a90871a706c05d00d93302e2f906d2f70a559706905701420302c46702d44d04d1fd0244490321fb02344701060b01e75b0287410495ef01a73d0315ed01973b0110ac0020ab08220700c0b10065eb01f20501735609c1b300905b0049870434be0384bc00f4bb00b4a103c49f01849d00e49b0032090070af0017f00009db1020003011b01aa02202a2a90952a70942a50932a307815a05c1530475640225450a70090202ab01541606170a05646a03f75e03d60f09d41404270802f46801241309a3f90c33f50623f30402ad02515d01300701675c0277070376ed0c46e907a6e704193302e60d04a46702d44d04d44903244701075b02874104973d03173b0110ac0020ab08220700c0b10065eb01f20501735609c4be0384bc00f4bb00b4a103c49d00e49b0030af0017f00009db1020005ba5b83011ff15805902606700401d2ad0250070160030480009325644154123f800802206815b0921530465420290004153f22aa15c15800902006815b0921531015420290080150050636b20642a310015d0136950ff0009324174154123f43f22ab15801505c1530475640485450a700201d15d01300701615b0c80009324174153f42ab1580080040150721fe00820108f5fa0605f205074b03974303545704544f03e5a706b59f0be1ae00a1ad0201a90871a706c2f906d2f70a520302c1fd0241fb02360b01e5ef01a5ed0190ac0020ab08220700c0b10065eb01f20501735609c1b30099870434bb00b4aa0154a201449f01849d00e49b0032090070af0017f00009db1020001b01aa0570140212aa02a2a90990090292a70982a50972a30772ad0252ff0573f304093302e7070376e704154307946702d44701075b02873b0110ac0020ab08220700c0b10065eb01f20501735609c4bb00b49b0030af0017f00009db1020003012fa2f82f61590590210ac6f716e6f516d4030fc4010fb7090424150485650ca6a30916a109600201d00506300902941309a3f30400070167070376e704154307993302e6b206446702d44701075b02873b0110ac0020ab08220700c0b10065eb01f20501735609c4bb00b49b0030af0017f00009db1020003012fe2fa2f82f62ab15905902105246801275c02760d04a1fe00820108f5f205074303544f03e59f0b35b903a20302c1fd0241fb02360b01e5ef01a5ed0190ac0020ab08220700c0b10065eb01f20501735609c4bc00f4bb00b4a201449f01849d00e49b0032090070af0017f00009db1020001ad0570200cd2060082030262010221ff0211fd0201fb01f205017209007,
0x104e2fc01c70802f2fb06e5b902b1aa0092ff05770703705800505700805d00d2f906d2f70a55970691b10a330100746801275c02760d03046702d44701075b02873b0110ac0020ab08220700c0b10065eb01f20501735609c30301b05b0049870434bc00f4bb00b49b0030af0017f00009db10200000003a5b802f70904e2fc01c2fb07c1ac00a1af0532ff0575b70547070370580050570081a90871a706c05d00d2f906d2f70a55970691b10a330100746801275c02760d03046702d44701075b02873b0110ac0020ab08220700c0b10065eb01f20501735609c30301b1b300905b0049870434bc00f4bb00b49b0030af0017f00009db1020001aa0090a61aa0141b10a33010070b10065eb01f20501749b0037f00009db1020000570080083f30070003010070a61aa0141b103405600505d0350590412ff0442fd05a2fb04b2f90592f70586e604000800744701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b00498704349b0030af0017f00009db1020003f33010070cc2aa02a69201d2a90992a70982a50972a30775430792ad02500701615800793302e3f20080003010080070210580050570a62fb06e1aa02205d00d2f906d2f70a55970691b10af15800744701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b00498704349b0030af0017f00009db1020003f230100803f46b05675e03d70b06160f0734170152000083f506241309a1ff0266e907a5bb05d7070370580050570a65b902b05d00d1aa0225970691b10af3f301d54303615b0c841404215d0130090296930cc2aa02070803300701693302e20302c46702d1fd0244490321fb02344701060b01e75b0285ef01a73d0315ed01973b0110ac0020ab08220700c0b10065eb01f20501735609c05b0049870434be0384bb00b49f01849d00e49b0032090070af0017f00009db10200030115800701d0050cb00309b0006925423f300800601d06815304600054315c15a15803601d00517600309b6b40c76930cc0071752aa0203f203c0090294150b50007083011580330a61aa0220560051b103405d0350590412ff0442fd05a2fb04b2f90592f70586e60403f202954309215a0361531011571741551732a31002a70662a50656950ff6b40c715d0132aa02093302e44701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b00498704349b0030af0017f00009db1020003011580090290a61aa0220560051b103405d0350080330590412ff0442fd05a2fb04b2f90592f70586e60403f203c70904241502044701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b00498704349b0030af0017f00009db1020003012aa1580200a61aa0220560051b103405d0350590412ff0442fb04b2f90592f70586e60403f202015d0132fd04e00803393302e7080b544701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b00498704349b0030af0017f00009db1020004153012aa1580201721b006959600d44701073b0110ac0020ab08220700c0b10065eb01f20501735609c49b0030af0017f00009db1020002fe2fc2fa2f82f605d0090350681530465420cb00401d00309b6930352a303b15b0333f203c7090424150392ad02515d01300701693302e0003012aa15800803300505902f0570a65b902b05d00d1aa0225970691b10af46801275c02760d03044701073b0110ac0020ab08220700c0b10065eb01f20501735609c05b0049870434bc00f49b0030af0017f00009db1020007083f230103c0761560361550751530c515d0130009322a315a15800803b0361570761550752a202a2a90742a70662a50656b409000401d00304856505c1530392ad02515d01300701615b03393302e000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294901744 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294901744) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294901744 12 c_Sw_m5s3_4294901744 (by decide +kernel)

theorem lb_m5s3_4294901744 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294901744 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294901744 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294901744

def f_m5s3_4294901756 (x : Fin 5 → Bool) : Bool := (4294901756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294901756 : List ℕ := [0x10000000000000000000000000000000000000025c005e73a9000000000000000000000004fa40eaa03a2f4000034800000000000000015801c8e30026d3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000621048cd400000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d33d550000000000000000000000000000000000000000000001fe9200000000000000000000001686a67b380000000000000000029ead562ae9c0094000013f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000918018458002c170b90000000003e8019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac158000057a6400000000000000000000000000000000000000000000000000000000000000000000000252000014400ae000d80000000000000000000000000024400ab141e84c1e801b6000000290000000000003f800012416afc9244218f076009a8000134998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af8025eb736129cc00000006a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c004a0c5a200000000000000000000000000000000000000000000000000000000b0801d8b6001154400000000000000000000b00010682509717c0000000000000000a60000555028039134b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f64700000de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d23994000000000000000000000000000000000000000000000000015dea0000000000000001a0b535b551a000000000002a0029b4ca5d2914e10f840280a1080c0c0e,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ca8400144ae54000055c0000000006833000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8000000230f60000000000000000000000000000000000000000000000000000000000001fa00000e25c000056cba000000000000000000006280000a34e9cc0064270000000001a0c600000000039858006e000038a42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d30c00004b2e80000000007e6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525a4000032cf2000000000000000000000000000000000000000000000000000000000000000000024c0000003f9640000000000000000000000000005966b58009158800000000000aa00000000017861e0000000000a400005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a20800143000000000000004400000023a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260000000008a000000000000000000000000000000000000000000000000000000000000000000000000000002300000011900000000000000000000000000000000002c0000239188980222000e80000000000000008800016f30030400000000000000000001320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a628fa380260003f000da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f14a003b5180000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4aa000000000000000000000000000000000000000000000000000000000000000acaa40000000000000000000000000000000000000000000000000000000000003e5120000000000000000000000000000000002bc0000000000000000000000000ee00000000000000000000000018c000000000c80000000c7005140000000024e887b800013b00000000000000013a9ccde709e000000000000023c000000000000000000001547e40df6eb71ae3200000000000001bd166d0022f156c80000d8004480000000000000000000030783c576ee778000086313b50a4f30bacc05f75211d2e800000000000002bb5c7b3e2a6fc6619ea4b333544cb5045c69311b0b06c0107243802402000020c1e0481400008483c0e0d0000214010039400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000940000000000000000000000000000000000000000000000000000000000000600000000020a0000000000000000010408800010381404001300002000486c3a1f25000000000000027b3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002700000120000000a0800000000000384b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc0000003012a00000000000000000000000000000000000000000000000000000000000024c000009c0000002a10e000000000000000000005e000002900000005a17000000000068e2000000000088400018a79f000013600000012c968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294901756 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294901756

def c_Sw_m5s3_4294901756 : List ℕ := [0x11af0ec1ad0ea1ab0e91a90e86e70993560971b30089870474bc01849b0032090110af0017f00009db0ff0002f71b00de0091a904c1af0611ad0601ab05e5960381a709d1b30089870470004462f92f61b005d0db0f02fc01e2ff0ef2f70ee2f90ed2fb0ba30301d9870470003001b10ba0d73000db48413f43013e44700a73b13d77813c62813b45602544e0223fa05044a02b3f604f74a0bf7420a75f208673e0595ee02d0aa0020b113a3f20be2040130ad0a62070d62030482010431ff0421fd03b1fb03a3560974d80e44aa0244a201749e01049b0032090110af0017f00009db0ff0005eb3540d701e2fd0f02ff0ef2f70ee2f90ed2fb0ba1b00db30301d98704700045744f44b4463000db0091af0801ad07f1ab0711a904c1a705a59603805c0d91b300898704700045744f44b4463001b00db01e2ff0a42fd05d6f603d6ee03705800505704d2fb0852f90612f70ec5a70a559f0eb59b0821ae0091a90db1a70d91ad0dd1ab0dc30301d1b300805b00498704700045744f44b3001b005c0d90a26eb0740580052fe01e05704d2fd0842fb04e2f90602f70ea59b08130301d05b00498704700044b3001ad05c0dd01e2ff0742fd09f6ea0a205800505704d2fb05f2f905e2f70e959b0a030301d05b00498704700044b3001ab05c0dc01e2ff0a42fb0752fd05d6f603d6ee03705800505705c2f90832f70e85a703059f04430301d05b00498704700045744f3001a905c0db01e2ff0742fb0732fd05d2f90a36ea0a26ee03705800505704d2f70e759f0a159b0bd30301d05b00498704700044f44b3001a705c0d90091a90441af0821ad0811ab0a01a70bd59e05c59a04d05600505d0d81b10d70590362f909a2f70992ff0742fd09f2fb0736e602a6ea09e1b300805b00498704700048544f44b4464313fb3f73f33010d71391ae0091ad1381a91371ab1361a709d1b30089870470002fe2fc2fa2f82f61b005d0d81355d413405c02f9870470004854313011b10d71331ac0091ab1321b102f30001e2fd1312ff1302f712f1af12e2fb0e66ef12d5d512c72512b70912a1a70e55b912944f1284851271a905b2f90bc59b0726eb09c0580050570d605d1265f312562912444612346912244b12160d09b5ef0bb0b002935609730301d1b300805b0049870474d80e44bc0184a201749e0107f00009db0ff0005eb2070d601e30102f2fb0ba1b00091af0801ad07f1ab0711a904c1a705a5961202ff0e32fd0e22f909a2f70996e60e130301d1b300898704700044705c0570d60e03510de35311f34f0dc35511e34d0db34b0d620611d9870473590df9db0ff0003560970132030482010431ff0421fd03b1fb03a5ea0070b00020ad01b75a11c0ab05973f11b3520e035511a3510d934f0d834d0d734b1003571192070972050159320474bb01449e01049b0033590df2090110af0017f00009db0ff0009870470132010431ff0421fd03b1fb03a5ea0070b00d92030dd2050159320472070de49b0032090117f00009db0ff0009873510d91187420265f30351fc0131ff03c1fb07e5ee0285ed0700ac0020ab05973f1172011162050152030dd2070979320474a201749e01049d0122090110af0017f00009db0ff0009873510b00d90131fd0981ff03c1fb07e5fa02e5ee0285ed0700ac0020b10075eb0d820311520111474b1130ab05973f1122050159320472070dc4aa02449e01049d01249b0032090110af0017f00009db0ff00098734f0d80152040132070979320472030482010431ff0421fd03b1fb03a2090119db0ff0009875eb34f0d80131fd03b1fb03a5ea0070b01012030d92010d81ff0d72050159320472070db49b0032090117f00009db0ff00098734d0d70020ab02d0ad0705ef0da5ec07e1fa0131fd1112050152030d92010d81ff0d720709793204749e01049d0122090110af0017f00009db0ff00098734d0b01010132030482010431ff0421fd03b1fb03a5ea0070b00020ab05973f1100ad01973c10f2050159320472070d649e01049d01249b0032090110af0017f00009db0ff00098734b10010e7ed10d7ef10c3f210b44610a00610905a1087f100349a1079320479861060ae1057e51047f31037eb1027e91017e71007e30ff0009db0ff,
0x108c5440533560974aa0244a201749e01049d0127f00009db0ff0003002051530ad05c0080600c860b04a0ac0020ab02d5ef0f34bb01449e0100af0017f00009db0ff0002030b005e0020ad04a0ab02d60a0c85ef0f32020131ff0601fd05e2010481fb0422070290b10075eb03a3560974bb01449e01049b0032090110af0017f00009db0ff0003002fb2040480495b80271a80090580051ab05f05d0481af0857091461a704305706346801f44a02b44901c44700a75c02373e02873d01973b00b0ac0022f70de0ab02d1b10ba1ad04e6eb07360d0af5ef04b3560971b300805b0049870474bc01849e01049d01249b0030af0017f00009db0ff0003002fb2010b00480305a603d1a80090580051ab05f05d0481a704305706345602544a02b44901c44700a74a02e73e02873d01973b00b0ac0022f70de0ab02d1b10ba1af0851ad04e6f70756eb0735fb0ae5ef03c3560971b300805b0049870474aa02449e01049d01249b0030af0017f00009db0ff0003002fb1ff0b006005b59b0721a80090580051ab05f44b0d905d0481a704305708b45602544e02244901c44700a74a02e74202673d01973b00b0ac0022f70de0ab0861b10ba1af0851ad04e6f70755fb0985f30353560971b300805b0049870474aa0244a201749d01249b0030af0017f00009db0ff0003002fb1fd0b005e0091ab0711a904c1af0851ad04e1b10ba5960381b30089870470004463002fb1a605d04809d05c00505906259805205b0049870470004482f61a70560430da5ee02d0aa0020ad0705ec07e49e01049d0120af0017f00009db0ff0001fb0b00420131ff0ae2010ad1fd0352030c81fb07e5fa02e5f202660b04a5ed0700ac0020ab0bf74302274b02544f05c45708b0560050590e059f0a15980521a60091a908373b0f205d0db4470df1af0611ad0601ab05e2070290b10075eb03a2050a86f71456ef0a36ea0bc2f70de1b10ba3560971b300805b0049870474bb0144aa0244a201749d01249b0032090110af0017f00009db0ff0003002f903b0d62060132030482010431ff0421fd03b1fb03a2090119db0ff0005eb20403a0d73550315ea02c0b10873f201600808a2a200f2a90c72a70c62a51442ab0c554308915202015b0a91590a80560050590e015507615708859f0a15980521a60091a908373b0f205d0db4470df2f70de2ad00e15d0061b10ba1af0611ad0601ab05e6ef0a36ea0bc9330153560971b300805b0049870479db0ff0003002f92050a80776930aa00400d2a400f0030512a90c72a70c62a308a2ab0c55430891520201590a815b0a91550761570881a60091a908305d0db1af0611ad0601ab05e2f801e2f70de1b10ba30102a2ad00e15d00600700c3f20be0090879330152040132070d62030482010431ff0421fd03b1fb03a5ea0070b00020ab0a70ad0196e703674302273c01c44700a2ff0742fd09f2fb07344f03744806235609730301d1b30089870474a201749d01249b0032090110af0017f00009db0ff00073a6ee6eb59e5990590e00776930aa00400d2a400f0030512a90c72a70c62a308a2ab0c554308915202015507615708815b0a91590a82ad00e15d00600700c30102a0090879330153f20c02040133540d72070d62030482010431ff0421fd03b1fb03a5ea0070b00020ab0a774302244f03759f0a11a60090580051a908305d0df0570e10ad00b1af0611ad0601ab05e6ef0a36e709a73a00a3560971b300805b0049870474a201749b0032090110af0017f00009db0ff0004472f91b00df14375d1424681414150c12040133540d72070d62030482010431ff0421fd03b1fb03a60d09b5ea0070b00020ab05973f02b44b0c45b904959a05b1a80091a709d2f70de1af0611ad0601ab05e0ad00b3560971b30089870474bc01849e01049b0032090110af0017f00009db0ff00073b2f91b005d0df00f2a90ac2a70ab2a50aa2ab0c36920776b50c200400d0030512a308a54308915202015708815507615b0a91590a82ad00e15d00600700c30102a4150c10090879330153f20c02040133540d72070d62030482010431ff0421fd03b1fb03a60d09b5ea0070b00020ab1400ad00b75d01f73a00a4690f144603805c0e75b80e559705a1a6009,
0x102174a02e75b01b0ac0022f70de0ab0942f903b1b10ba0b108735609730301d1b30089870474bb0144aa0240af0017f00009db0ff0005fa3002051aa1a605907000f2ab03f2a90d26b303e6a30d100400d0030b12a506454b05615402015b1591591582a70704031573fa0505f202674302244f03705800505707a1570f85a703059f0441a80091ad0841530602a308a05d0a300901645602541307c44700a3f302c74a02e60b04a73b00b5eb0d75430830ac0023550312ad00e15d00600700c0ab0941b10ba0b10879330156ef05d3560971b300805b0049870474bb0144aa0244a201749b0030af0017f00009db0ff0005fa3002fd2051ae1aa1a60700a42fe01e2fd0841ac0092fb0751af0a51ab0931a90301a70d06f608b5a607a45602574a02e5fb0554030a805d0a32f70de44700a3f302c2f903b1b10ba73b00b5eb0a635609730301d1b30089870474aa02449b0037f00009db0ff0003f73002050ad0570a40eb1ae0091ab06b5b81561ad0b51a904459e05c46801f44e02275c02374202660d0575f30504150393fb0926b504069b0912a800f2a70796a20611a707656504655308d54b0561540202ab03f15b0cf1590b415706a6b303e54605800400d00309069709b1530602a50a12a308a05d0a300901654308341307c44700a3f302c2ad00e15d00600700c1b10ba60b04a73b00b5eb0a69330153560971b30089870474bc0184bb0144a201749b0037f00009db0ff0004033f73002050ad0570a80163f302c00808a5eb0d72a200f5430833550312ad00e15d0060b10879330152ab0b32a90692a70ce9db0ff0006972a420509b0c14140c26b40c32aa00f2a50cd6970cc3f71552a90ac2a70ab69207700400d0030513f20be2a308a00908760d09b5ef0bb5430832ad00e15d00600700c9330155ea0074bc01849e01049b0037f00009db0ff0002050b10870131fd09820104b1ff03c5fa02e5ee0280ac00220305e1fb0422070290b10075eb03a0ab09d3560974aa02449e01049b0032090110af0017f00009db0ff00074a73e2040a71541b00995960380004463f205d0a300d0030b000505454708c54405315202015b0f73f608f6ea07e3f50681a90306e90675a603d1a704305800505708b6f707b2f70de1590661570654030a115506415d00600700c1b102f93301a05b00498704700045744b4483012a505c0080a21536a20615530c915202015b0f715906615706515506415d00600700c0009324032a50080a115215a02015915115715015514f15308a15d0060009322a300808a01320305e1fb0422070291fd0350b10bb20104b1ff03c5f20865ee02d3560974a201749e0102090117f00009db0ff0002040ab09d0091af0801ad07f1ab0711a904c1a705a1b30089870470005971b00990132050501fd03520104b1ff03c5f20865ee02d0aa00220305e1fb0422070290b10075eb0d73550c00ad00b73a00a3560974a201749e01049b0032090110af0017f00009db0ff0004473fa3f208914e2aa00f2a50aa2a314d2a90ac2a70ab69207700400d0090f61b00d82ff0e32fd0e22f70992fb0e60030515430832ad00e15d00600700c6e602a93301a0006ee3f33012f805d08514c15a02015914b15714a15514915308900054315c0830091af0821ad0811ab0a059a0a21b102f0580051b300805b0049870470006ea44b3011a81a605c05607e00d0050390030b14140573fa05060c0235f202675d01f74302246902744f03770908e6ef05d2fc01e2ff0a42fb0756f603d05800505707a45602574a02e5fb05540306156504655308d54b05615402015306005d0382f70de44700a15b0f51590cb1570b215d00600700c2f903b1b10ba73b00b9330155b90495a703059f04459704c6b50456a307935609730301d05b0049870474bc0184aa0244a201749b0037f00009db0ff0003002a72051a90ad00807014800400d0030ca0006a25524030080060610d945602574a0bf44e0227420a744a02b73e0591b10ba3560974aa0244a201749e0107f00009db0ff0003000ab05c0590d944e02244a02b45602574202673e02874a02e5f30505ef04f5fb0553fb0b13f70b040307800200d0050543f51475ed07000700c9330151b10ba5530c954b0f4547,
0x146702144700a73e02875b01b73b00b0ac0020ab02d5ef04f3f70586970692a800f2ab06f00400d6a20610030785530f92a70b22a308a0090163f302c5eb0d75430833550312a50652ad00e15d00600700c0b108793301554706a3560971b300805b0049870474bb01449e01049b0030af0017f00009db0ff00040320515708815c2aa00f2a915b2a70f52a308a0090163f302c5eb0d75430833550312ad00e15d0060b10879330159db0ff0002a420515b07c04a60a07c0ac0020ab02d5ef04f3f70585470b441203e00400d0030ca6b203f6a306f6970b32aa00f2a90fb2a308a0090163f302c5eb0d75430833550312a50662a70cb2ad00e15d00600700c0b10879330154bb01449e0100af0017f00009db0ff00040320515904a0091ad0b61ab06b1a90491af0341a70435b80275b70322f70de0580051b102f05706305d0a346801f44a02b46702144901c44700a75c02373e02875b01b73d01973b00b0ac0020ab02d70904160d0576eb08f5ef04f4150393f70586b50406970692a800f2ab06f6a20612a70b200400d2a308a0090163f302c5eb0d75430833550310030782ad00e15d00600700c0b10872a50655650fa5530f954706a93301a3560971b300805b0049870474bc0184bb01449e01049d01249b0030af0017f00009db0ff00040330120515708b0050570630590676eb08f6e806830006044a02b44901c73e02873d0190ac00205d0a30ab02d4470895ef04f3fb0923f705869b0916970692a800f3f40542ab06f2a707900400d6a20610030785530c954b0f42a50a12a308a0090163f302c5eb0d75430833550312ad00e15d00600700c0b108793301554708c54405335609705b00498704749e01049d0120af0017f00009db0ff0004032051530600091ad0b61ab06b1a90491af0345b80275b70321a704305800505715a44e02246801f46702144901c74202675c02375b01b73d0190ac0020ab0862f70de1b102f05d0a370904160d0576ef0965f30504470894150393fb0926b504069b0912a800f2ab06f2a70796a206100400d2a50a12a308a0090163f302c5eb0d75430833550312ad00e15d00600700c0030780b108793301a56504655308d54b0563560971b300805b0049870474bc0184bb0144a201749d0120af0017f00009db0ff00040330120515508601f46902775c02370904160d0574150396b50452a600f2a90d26a30d15650461540201590b415706a15305315b06e2ab03f54605854505456306d6b303e00400d00309069709b5b90b61ac0091ab0931a90301af0343f50682a50a25a603d5b70326e906744a09c1a704305800505708b2f70de1b102f05d0a345602541307c46702144901c44700a74a02e60b04a75b01b73d01973b00b0ac0020ab0946f707b6ea09e3000752a308a0090163f302c5eb0d75430833550312ad00e15d00600700c0b10879330155fb0553560971b300805b0049870474bc0184bb0144aa02449d01249b0030af0017f00009db0ff0004023f720507506d56206e00400d15a0200030951590661570651550646b50d32a407541405760c02375d01f46902770908e2fc01e2ff06c2fb05f5b906b7070331aa07005800515306005d0a31a704341307c46702144901c44700a0090160570a460b04a75b01b73d01973b00b3f302c0ac0025eb0d75430830ab09435503115d00600700c2f70de5fb0550b10879330152f903b1b10ba35609730301d05b0049870474bc0184bb0144aa02449d01249b0030af0017f00009db0ff0004023f730020507501f75c02346902760d05770908e4150392fc01e5650466b50452ff06c2fb05f5b906b1540202a600f7070331aa0701590b415706a15b06e2ab03f2a90d205800515306054605856306d6b303e6a30d105d0a300400d2a308a1a704341307c46702144901c44700a0090160570a460b04a75b01b73d01973b00b3f302c0ac0025eb0d75430830ab0942f70de3550312ad00e15d00600700c0030905fb0552f903b1b10ba0b108793301569709b35609730301d05b0049870474bc0184bb0144aa02449d01249b0030af0017f00009db0ff0004023f73002a42050750756f603d5a70301a80091ad04e2fa01e2fd0702ff06c1af0347070335b7032456025467,
0x12a70cb2a308a2ad00e93301a30001d0002aa2a41590080310586970692a800f2a70b254706a2a308a2ad00e93301a30001d0003f72aa2a415700800502d0201590661550642a400f2a308a2ab0b32a90692a70ce15b0cf15706a15308c0090166960905460b03f30515430832ad00e15d00693301a30001d0004033f700302c01e73f02b44b02c35609700005701e07a45602574a02e5fb0ae1fe0132010ad1fd0355f202674302244f05c5a703059f0441a80091af0821ad0811ab0a01a70bd1b102f05d0c459a04d30001d0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b30089870474aa0244a201749b0032090110af0017f00009db0ff00044b05702c0a51ae0091a70d01b102f05d0fc1ad0b559e05c44e0227420265f30351ab0931a90301fc0135a607a20104b1ff03c4560255ee02874a0a730001d0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b30089870474a201749e01049b0032090110af0017f00009db0ff00073e05701e05c44e02259f0b57420261ac0095f30351af0a51ab0931a90301a70d01fc0135a607a20104b1ff03c4560255ee02874a0a773f02b44b06305601d6eb0311b10ba0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b30089870474a201749e01049b0032090110af0017f00009db0ff00030001d04e1ac0091ab05f2ff06c1a905b1af0341a705259b0727070335b703259906205800505d03859709946801f75c02360d0b81fc01320104b1ff03c5ee02873f02b44b01d1b10ba46702144901c44700a75b01b73d01973b00b0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b300805b0049870474bc0184bb01449e01049d01249b0032090110af0017f00009db0ff00030005601d08e70802746801f75c02360d0b71fe0132010ad1fd0355f202674302244f0376ef05d2fc01e2f70de2fb0482f903b5b904959f0441a808b2ff06c1af0341a70527070335b703259906205800505d0385970991b10ba46702144901c44700a75b01b73d01973b00b0ac00220305e1fb0422070290b10075eb03a0ab09d20501535609730301d05b0049870474bc0184bb0144a201749d01249b0032090110af0017f00009db0ff00044b30005601d0150b10870002050150701a70430580050570631ab0dc05d03844a02b44901c44700a73e02873d01973b00b0ac0025970992f70de0ab02d6eb0311b10ba5fb0555ef04f3f707540301530102c35609705b00498704749e01049d01249b0030af0017f00009db0ff0002050b00150742fe01e2fd09f2fb0732f70de2f903b1b10ba30301d9870470006eb30003107e1a90301a70435a603d2f70de0580051b102f05d0a33f302c5eb0a605706345602544a02b44901c44700a74a02e73e02873d01973b00b0ac0020ab02d6eb08f6f707b5fb0550b10875ef04f3f707540301535609705b0049870474aa02449e01049d01249b0030af0017f00009db0ff00030120502c15d2fa01e2fd05d6ee03759f0441a80091ab05f1ad04e2ff06c1af0347070335b70320580050570a444e02246801f46702174202675c02375b01b0ac0020ab05960d0575f305005d0a34470891a70764150393f60d53fb09200400d0030782f70de2f903b1b10ba3010866b504069b0912a800f2ab06f2a70796a206156504655308d54b0565460d415402015b07c2a50a12a308a0090163f302c5eb0d735503115306015904a1570885430832ad00e15d00600700c9330150b108735609730301d1b300805b0049870474bc0184bb0144a20170af0017f00009db0ff00040320501505f2fa01e2fd08e2f70de7080272f903b1b10ba5b906b30301d9870470004693002fe1ab05c05905f0842fc01e2fb04e2f70de2f903b1b10ba30301d9870470003002fe1ad05c04e03a2050875ea0070b00020ad01b75a02146603370606c0580052fe01e05704d2fd0842fb04e59b0812f70de1ac0090ab0592f903b1b10ba1ab0dc35609730301d1b300805b0049870474bb01449b0030af0017f00009db0ff00044b3001ae1a81a605c08b00505903205704d5b603459b0821ae0091a70881a90f81ad0dd1ab0dc1b10ba30108b05d0a344a02b,
0x120501535609749b0032090117f00009db0ff00060d02e0132010af1ff0b71fd0b860c02375d01f4690277090414150396b50405b902c1af0345b703230001d46702175b01b0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560974bc0184bb01449b0032090110af0017f00009db0ff00056454a2a91b01a805900502d00505906205d03859805259705a1a60091ad0b61ab06b05701e44901c44700a73d01973b00b0ac0020b10075eb03a0ab09d2050153560971b300805b00498704749d01249b0030af0017f00009db0ff0005b91b01ae1a802c02c2a400f2ab0b32a90692a70ce15b0cf15308c6960905460b000200d0050202a308a2ad00e00700c93301a30001d0004123f73f415400802002015903115702d2a502c15305315b06e54505456306d2ab03f6b303e15d00693301a30001d0004123f73f415400800502006615802015706515d00693301a30001d0002a515a15415202c02015906615706515305315b06e2a404354505456306d00400d00303015502e3fa0966ee03744e0227420265f30ad41404170802746801f75c02360d0af2000131ff0241fd02c5b904959f04400901641307d3f50683f302a7070336e90676e703605800505701e54308315d00600700c93301a30001d46702144901c44700a75b01b73d01973b00b0ac00220305e1fb0422070290b10075eb03a0ab09d20501535609705b0049870474bc0184bb0144a201749d01249b0032090110af0017f00009db0ff00044b1a905c0240fe69a0fd2aa00f2a308a2a90402a70452a50d30090166b40953f30515430832ad00e15d00693301a30001d0004153fb15400303000f2a90402a70452ab03f6b40396b303e00400d2a50642a308a00901641307d3f302a0030b97070336e70365650465430832ad00e15d00600700c93301a30001d46702144700a75b01b73b00b0ac0020b10075eb03a0ab09d2050153560974bb01449b0030af0017f00009db0ff0004153fb15505902e00f2a90402a70452ab03f6b40396b303e00400d0030b956504615403b2a50a240207b6f603d45602574a02e5a70305fb0ae2a308a41404100901670802741307d3f302a46801f7070336e703675c0230580055b904960d0b705701e5430832ad00e15d00600700c93301a30001d46702144901c44700a75b01b73d01973b00b0ac0020b10075eb03a0ab09d20501535609705b0049870474bc0184bb0144aa02449d01249b0030af0017f00009db0ff00044b1ff1a905c02406f6a20ca2aa00f2a90402a70456b409500200d2a308a0090163f302a6e70360050435430832ad00e15d00600700c93301a30001d44700a73b00b0ac0020b10075eb03a0ab09d20501535609749b0030af0017f00009db0ff0004154032a415405903b00f2ab0fe2a90402a704569a0fd6b409500200d00504315503b3f702c40207b6f603d2a50a245602574a02e5fb0982a308a4140413fa0960090167080276ee0373f302a46801f44e0226e703675c0237420260580055b90495a703059f04460d0b85f303505701e5430832ad00e15d00600700c93301a30001d44901c44700a73d01973b00b0ac0020b10075eb03a0ab09d20501535609705b0049870474bc0184aa0244a201749d01249b0030af0017f00009db0ff00044b1fd1a905c02c00f2a90402a70456b40395650fa15602015903115b06e2ab03f1530532a308a56306d6b303e54505400901641307d3f50683f302a7070336e90676e70365430832ad00e15d00693301a30001d46702144901c44700a75b01b73d01973b00b0ac0020b10075eb03a0ab09d2050153560974bb01449d01249b0030af0017f00009db0ff0004152a41540590050430b100200d0050d554b0565460d400700c93301a30001d0003fb3f615500803b0796a20612a600f2a909155308d69a09254b05615402015702d1590311530532ab03f15b06e5450546b303e56306d00400d00302c2a308a00901641307d3f50683f302a7070336e90676e70365430832ad00e15d00600700c93301a30001d46702144901c44700a75b01b73d01973b00b0ac0020b10075eb03a0ab09d2050153560974bb01449d01249b0030af0017f00009db0ff0004033fb3f72a405902c0fb2a800f,
0x100d0030b90050d55650465460d41540084140417080275b902c0090161af0343f709e1a905b3f302a5b70326eb09c59b0726e70361b102f05800505d00f44b00e46801f75c02360d02e05701e54308315d00600700c93301a30001d46702144700a75b01b73b00b0ac0020b10075eb03a0ab09d20501535609705b0049870474bc0184bb01449b0030af0017f00009db0ff00000002000400d0030080090163f302a6e703605800505d00f05701e54308315d00600700c93301a30001d44700a73b00b0ac0020b10075eb03a0ab09d20501535609705b00498704749b0030af0017f00009db0ff0001540080935a603d1aa0096f707b1ad0b540303b59e0372a50d36ef0966b40953fb0304140417080275b902c1af0341a905b1a70525b703259b0725990621b102f05800505d00f44e0227420265f30351fc01320104b1ff03c4560255ee02874a0a773f02b44b00e46801f75c02360d02e05701e30001d46702144901c75b01b73d0190ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b300805b0049870474bc0184bb0144a201749e01049d01249b0032090110af0017f00009db0ff0001540030080cd2a40436970cc4140417080275b902c1af0343f709e1a905b5b70326eb09c59b0721b102f05800505d00f44b00e46801f75c02360d02e05701e30001d46702175b01b0ac0020b10075eb03a0ab09d20501535609705b0049870474bc0184bb01449b0030af0017f00009db0ff0001540050200856ef0963fb1602f909a1b00091af0801ad07f1ab0711a904c1a705a6e602a3f20a359f0fc59603844e0227420265f30351fc01320104b1ff03c5ee02873f02b44b00e30001d44700a73b00b0ac00220305e1fb0422070290b10075eb03a0ab09d2050153560971b30089870474a201749e01049b0032090110af0017f00009db0ff00005d00f00f2a90ac2a70ab2ab0c36920772a308a6b50c22a50cd6970cc3f715f00400d0090f641515e0030515b90f159b0c41b00091af0801ad07f1ab0711a904c1a705a3f20a359603805c00505902046801f75c02360d02e05701e5430832ad00e15d00600700c93301a30001d44700a73b00b0ac0020b10075eb03a0ab09d2050153560971b300805b0049870474bc01849b0030af0017f00009db0ff00044b00e03f2aa00f2a70452a902d6b303e6b40392a506454b05600400d0030b95650461540203f608f41307d3f50686ea07e4140417080275b902c1a90247070336e90671b102f2a308a05d0a30090161af0341a70523f302a5b70325990626e703646801f75c02360d02e05701e5430832ad00e15d00600700c93301a30001d46702144901c44700a75b01b73d01973b00b0ac0020b10075eb03a0ab09d2050153560979870474bc0184bb01449d01249b0030af0017f00009db0ff00044b0590200af2000131ff0b71fd0b820305e1fb0422070290b10075eb03a]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294901756 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294901756) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294901756 12 c_Sw_m5s3_4294901756 (by decide +kernel)

theorem lb_m5s3_4294901756 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294901756 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294901756 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294901756

def f_2 (x : Fin 5 → Bool) : Bool := (4294836224 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294836224

def f_3 (x : Fin 5 → Bool) : Bool := (4294901744 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294901744

def f_1 (x : Fin 6 → Bool) : Bool := (18446462594436825088 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨4, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨4, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨4, by omega⟩ ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294836224 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294836224

def f_6 (x : Fin 5 → Bool) : Bool := (4294901756 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294901756

def f_4 (x : Fin 6 → Bool) : Bool := (18446462594437611520 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨4, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨4, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨4, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨4, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨4, by omega⟩ ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366683253975865241362017690845184 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99552__k8

theorem PEqualNP.Outside.V_meta_99552__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975865241362017690845184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975865241362017690845184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99552__k8.upper, PEqualNP.Outside.V_meta_99552__k8.lower_0⟩
