import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98825__k8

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

def f_m5s3_4294626304 (x : Fin 5 → Bool) : Bool := (4294626304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294626304 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000006100000000000000000000000000000000000000000000000000008140600ff7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000000000000000000000017000004f00000004ec00000000000000000000000000000000000000000000000000000000000000001339900000000000000000000000009b8000000000000000000000000000000000000000000000000000561e0000000000000055000000000000000000000000000000000000000000000000000000001310a84a5c00000000094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000004000000000000000007d800de1200458011200000000000002320000000000000000000000000000000001f8000000000000000000000000000000000000000000000005f800000000000000000000000000000000000001f4008587230008a0022000000019a000000000000000000005680001150000000000000000000000000000000000003b000000000000000000000e80000002260000000000000000000000000000000000e4000000000008780000001a00000000044400000000000000000000000000000f70d1246230178b85a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a91cf4f200000000000000000000000014e000049c0000004fd24d1291b1220000000000000000000000000000000000000000000000048000000000000000000000000000000014c968000000000000000000000000a3801608e4998e3c0000000014b0000288000000000d0000000000000000000000000000000000000964980000000000000528028600000000000000000000000000000002998e0000522414900494000000000014100002840000001eaf431184c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c586ac4bc00000000000000016e0000310000087110871b4e00000000000000000000000000000000000000000000000000000000001306080000000000000000000000650026cb4000051400006780000af0000000000000000000000000009580000000000156009880000000000000000000001465400000000010400000000000000000080944d19d32890c8344a16058102009,
0x1000000000000000000000000000000000000000000000000000000000024800000000000000008a00000000000000000000000000000631b80000000e0000083801fa003587400000000000000000000000000000000000000000000000000023c00000000000000000000000000000000000000bb0000000000000000000000000004100001060023400002980000000000194000000000000000000d3000000000000000000000000000000000000002c8000000000000000000da000000000000000000000000000000000000002c0000000001f4000061ca0000000000000000000000000000005d6f800000000001140000000004b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021800004d80000000006a000000000000000000000000000005b2040000001a400009d0000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025ec00000000000000000000000000002a0000135000000000380000000000019c000000000000000000ae0000000000000000000000000000000000003bca80000000000000002a4ea0000000000000000000000000000000000000039800000000000000000108000000000000000000000000000002270258011c000005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000000000000000000000000000000000000000006e0000001e0000000000000004c0000003ac00e7000000000000000000000000000000000000000000000000025c0000000000000000000000000000000000000000001780000000000000000000000000000000000000000002522b00001de0074801ca0065800000000000000000001a4000000000ea0000000000000000000000000000000166000000000000000000002e000000000001d000000000000000000000000000000230000000000000000720006c0000000000000398000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000047e4264512840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f06a00000000000000000000000012200000000000000000000001e20000000000000000000045bc9e68642a110600000000000000000000000000000000000000000000000000000000000000032280f07a3e1da9000000028ea14fa75360b0481800000000000000000000663f2b154b6664a80173390028000009a3b5d8ee0100000db16220480300001b4180a83c00006e828180800001bc010011c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000005000000000000030000000000022e000000000000000000007b00000000000000000000000ba00000000000000000000001b20700001b0000032400000000074000035c00000000000003880000000009c0000000000000003583c0000000001400001aa0000001a80570b89c648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300000001e8d00000000000000000000000000000027800fe000014400001c80000001307c000000000011a0000000000000000000000000007c80000000000000000000000000000000000000000000000000005e80000000000000000000000004600000590000000171080000000000000cc000000000000010e9fa880000000000000000000000000000000000047568000000000000017d3cbe00000000000000000000000000000000004d4ead400000000000002715cfc0000000000000000000000000000e6e000f61b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294626304 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294626304

def c_Sw_m5s3_4294626304 : List ℕ := [0x141500305311a5640290020080050410090213f70333f30195ef0565eb01a54604054306600700793300120402349f01349b0047f00009db0d30004151550ad0300a32fe0182f70a22fd0632fb0a12f90a030301798702b0007093001af05c02f0151af0a61a90a51ab0a45bb06d59d0575a106c1b301498702b00046a45044c1b01ac1a605902e0182ff0a32f70a21ae0152fd0632fb0a12f90a01ab0511a906b70806a5b801c3030171b301498702b00046f4693001b01ac1a605c05702d09b56506815200a15709f4140112a202460c01e0aa0030ad01a5ea0193f202154309615906415509a5570530b106915d00b9330012040234bc00549b0040af0027f00009db0d300040715a00902c09615b03f5420213f308715906455705340601b5fe02015d00b9330012040234ae0067f00009db0d30002a20ab00902411960a1180ac0030ab0205ff1172020242010301ff02f1fd02e1fb02d20708a0b100d5eb02c3560824bb1164ae00649b0042090230af0027f00009db0d300020402311560c01e0aa0030ad09e5fa1144bc0054ab0390af0027f00009db0d30002010b00301135fe0200aa0030ad09d5f41124ae0064a50260af0027f00009db0d30001ff0b002f11160c01e0aa0030ad0565ee1104bc00549f0130af0027f00009db0d30001fd0b002e10f5fe0200aa0030ad09c5f010e4ae0064a101d0af0027f00009db0d30001fb0b002d08320602420303020102f1ff02e1fd02d1fb02c2090239db0d30005eb20402c10d56506841401160c01e0aa0030b10690080322aa00c2a903e2a70552a505415a0870ad01a2ad0095ea0199330014bc00549b0040af0027f00009db0d30004073f32a220508710c56b10b15600a15309b15509a56506855705300800800509541a01f41401161206760c01e0aa0030b108b6930880030285430961590875fe10a0ad01a2ad00915d00b0070075ea0199330014c20104bc0054ae00649b0040af0027f00009db0d30004073f32a220515a08700a15709915506615309800054315c15a1580960972aa00c2a91092a71082a50960006932ac2a208800c2ab0972a50966920952a90650040080090530030282ad0090070072a70945560645430930009324073f32a21590871072fe0182fd0637081066fa1052fb1042f91032f710205800f0570525b90515ab09230301705b00e98702b00046945b3001ab05c0851012aa00c2a91002a70ff2a50fe2a30fd0006d02ac0840183010312f903d2fb03c2fd03b2ff04f2f703a1b00151af0911a70905b90fc1ab08f5b308e4630fb1ad08d1a90625ab08c05800f0570834690fa45b0f96070f805d0f74460f660d0505ff08b0b008a3560823030171b301405b00e98702b4bc0054b60f54ae0067f00009db0d30005eb2070830183010312f903d2fb03c2fd03b2ff04f2f703a1b00151af0f41ad0f31ab0611a90601a705f5960893030171b301498702b00044705c05708308834d08334f0843510853530f23550f134b0822060f098702b3590879db0d300035608202420303020102f1ff02e1fd02d1fb02c5ea00d0b00030ad04e75e0ef0ab01674f0ee3520883550ed3510d734f0d634d0d534b0d43570ec2070eb20500193202b4bf0274ae00649b0043590872090230af0027f00009db0d300098702b02420303020102f1ff02e1fd02d1fb02c5ea00d0b00030ab02575d0ea0ad08674a0e920500193202b2070854bc0054ab03949b0042090230af0027f00009db0d30009873510d702420303020102f1ff02e1fd02d1fb02c5ea00d0b00030ab01674f0e80ad05e7440e720500193202b2070844ae0064a502649b0042090230af0027f00009db0d300098734f0d602420303020102f1ff02e1fd02d1fb02c5ea00d0b00030ab02575d0e60ad04d73e0e520500193202b2070834bc00549f01349b0042090230af0027f00009db0d300098734d0d502420303020102f1ff02e1fd02d1fb02c5ea00d0b00030ab01674f0e40ad04c7400e320500193202b2070824ae0064a101d49b0042090230af0027f00009db0d300098734b0d40e27ed0e17ef0e03f20df4460de0060dd05a0dc7f100449a0db93202b9860da0ae0d97f30d87eb0d77e90d67e70d57e50d47e30d30009db0d3,
0x100b93300120402300041b4072aa2a415a15815615400502e03544a0c273f07d6ea0c15ee0333f604154604015400a15b0322aa00c2a507769f0762a30a92a91322a71313ff07515313015912f69d0a86ab12e3000855f70b31570c054d07455b0bf3fd07340b0be00400846801245a02a5f50bd6030bc00301a75c02574e0160aa0030b102e75612d7460b246208e4520b174405b7520bb45006c45e0ba05800f05d0245b208f5ae12c5a212b5a00a40090192ad00915d00b00700793300120402335608205b00e98702b4bc0054b30b94ae0064a70704a502649f0130af0027f00009db0d30001ab0ac05602400800504a0030284310493f20486290475ea00d00901954303f6d00842ad0090070079330012040234d804649b0047f00009db0d30007570b102e00800504a0030284310493f20486290475ea00d0b00030ab01674f02a45b08105c00f05902c5aa06200901954303f6d00842ad00900700793300120402335608205b00e98702b4d80464ae00649b0040af0027f00009db0d30001a90ac05602c00c2a90652a30b815800a15712a1530a72a70ab54f1292ab0b715b0b62a50771550406b70b556708054907269f07654704141707f3f90713ff0753f703300400860f07e5f10b45f70b35ef07d00301a0aa0030b102c74e12873e03544a12745a08c75e03646a06d5ba1267460b24520b15a212574004544c05759c0a559a1245aa0620090192ad00915d00b0070079330012040233560824bf0274a70704a101d49f0130af0027f00009db0d30001a90ac05902c00800504a0030284310493f20486290475ea00d00901954303f6d00842ad0090070079330012040234d804649b0047f00009db0d300074f0b102c00800504a0030284310493f20486290475ea00d0b00030ab07976302246f1235be12200901954303f6d00842ad0090070079330012040233560824d80464c201049b0040af0027f00009db0d30001ab0ac05d0240611aa0151a90601af1212ff12059605c05c00f05902e70902145105b74505e46b03644d04544707b75f04e74104c73b07a3560821b301405b00e98702b4bf0274a50264a101d49b0047f00009db0d30001b01ac1a60ad05602111f1ae0151ab0611a906059605c59a07c05c00f05902e46b03645105b44d04544b03544707b75f04e74505e74104c73f04d73b07a3560821b301405b00e98702b4bf0274a50264a101d49f01349b0047f00009db0d30007091b01ac1a60ad05602100c2ab0322a903e2a70552a50542a305a15a00a1550b015904315704215305956a03456402955606f41a01f41401140601b61206760c01e5fe0200090192ad00915d00b9330012040234c20104bc0054ae0067f00009db0d30000ab00301a02c15b05a2a202440601b5fe0200aa0030ad01a5ea0190b10693f202154303f9330012040234ae00649b0040af0027f00009db0d300000901903f15a00a15909315709915506615309815d00b93300120402300054303f03f15a02c54202140601b0080083f30195fe0580050635eb01a0ac0030b105000305360c06e0ab01674f02a45b0525ab0af1ae0151a706441411e1ab0511a906b5b801c70806a1b10310070079330012040233560821b301498702b4bc0054ae00649b0040af0027f00009db0d30004693011ac05c05705003f15a02c54202140601b0080085fe05800305374f02a45b0525ab11d3f30190050635eb01a0ac0030ab0797630220b105046f04460c06e5bf0780070079330012040233560824c20104bc0054ae00649b0040af0027f00009db0d30004151a705706400c2ab0322a903e15a00a1590ae5530ad4030ac5fb09e2a70ab2a507769f0763ff0755f711c1570aa2a30a954d07469d0a83fd0735f509d1530a75490723f90715f109c00902154311b1550405470413f70333f30195ef0565eb01a2ad00915d00b9330012040234ab0394a70704a50264a101d49f01349b0047f00009db0d30000ad0050630322aa00c0090212a903e2a70552a50542a305a54303f15a00a15305955606f40601b3f30191550305fe0585eb01a0ac0030b105015904315704260c06e0ab0165640292ad00915d00b9330012040234bc0054ae00649b0040af0027f00009db0d300074e,
0x19db0d300000005d56a03415200a15904315704241a01f15503056402961204b41401176302260c03846f04475d01246901c05600f05d07c0020080050630590d24570d174b08644b03573f04d5bf1495b90d05a60cf59b1481ac0041b100c15b00900901915d00b00700793300120402335608205b00e98702b4c20104bc0054ab03949f0137f00009db0d30000ad01003a2f60182f903d2fb03c2fd03b2ff04f30100c30301798702b0001b100c1473f70335ef05659a07c05c03144b03573f04d0ac0030ab00c0b100d20402335608298702b49f0130af0027f00009db0d30003011b100c01b4071465fe0205ab08105c03130001845a02a2f903d2fb03c2fd03b2ff04f2f703a74e01620402335608230301798702b4ae0067f00009db0d30001b10ab00c0aa15600a15514554d0745490723fd0733f90715f50bd5f10b474405b74004515914445006c44c0571530ce5550cd4050cc5fd0cb74c0ca4580c905800f05d03700400846801200301a75c0250aa0030ad0045b80905a81435a014259c0c659814159705f0570141a600c15b0090b100d00901915d00b00700793300120402335608205b00e98702b4bc0054ad0c84a50264a101d0af0027f00009db0d30001b01ac0040183010312f903d2fb03c2fd03b2f703a1b000c2ff0c71a70c670b0c559d05705800f05d05c44707b1ad14046b03675f04e44d04574104c73b07a35608230301705b00e98702b4bf0274a101d49b0047f00009db0d30005995960ad05600413f15600a1590c430105015501515305d56a03441a01f46801200200861204b75c0380050630ac0030ab01e76302246f0445bf07860d01141506405d05c44708959705f1a600c15b0090b100d00901915d00b0070079330012040233560824c20104bc0050af0027f00009db0d30001b01ac0570140281550150560211570140020080050630ac02415b0090090190070079330012040230001b01ac1a600c00c2ab0322a903e2a70552a50542a305a0090192ad00993300120402300015b00902d1b113e1a70785be04446e02276204b61301f41b03456b0b030105005d0375b801c46801275c03800200860d0110050634150300090190070079330012040233560824c20104bc0057f00009db0d30001ac1550ad0570150151af02f1ab05170806a1a913d30105005d0375b801c46801275c03860d0114150290020080050630560210ac0245650420090190070079330012040233560821b301498702b4bc0057f00009db0d30001b01ac1a615701402e5ba0a65b80911ae0151ab0241a902c05703f0aa0030b100d1b301498702b0af0029db0d30001b01ac1a60ac02407976302246f02d30105005d0375b801c46801275c0253560824c20104bc0057f00009db0d30001b01ac1a60ab05703f02d30105005d0375b801c46e02246801276204b75c03861301f60d01141b03441502956b0c456504315800a15305955606f4060280560210ac0030ab01a0b100d15d00b9330012040233560824c20104bc0050af0027f00009db0d30001b01ac1a615a15615400302813c5be04446e02276204b61301f41b03456b05d15200a15904356402941401160c03875d01246901c5b906b1a80151af0af1ab0925aa05245a02a74e0580560210ac0030ab01a5ff01b0b100d15d00b9330012040233560821b301498702b4c20104bc0054ae0060af0027f00009db0d30004061b01ac1a615a15615400302804a0040080030284310493f20486290475ea00d00901954303f6d00842ad0090070079330012040234d804649b0047f00009db0d30000b100d02e1570532ab0b72a513b15b0b66b70b51550c356708041707f60f07e75e03646a06d41a01f61206705800f05d03700400846801241401140601b00301a75c02560c01e5fe02000901900700793300120402335608205b00e98702b4c20104bf0274bc0054ae0067f00009db0d30005bb5b90ab05602e0652a800c2a70942a30b815802e0090192ad00993300120402300041b4072aa2a415a15615400502e13a6b41392a800c2a71382a309f5650420090192ad0099330012040230004152aa2a41570050531372a800c2a71366ba1356a61342a313356b05d55705915200a0090192ad00915d,
0x10182ff0c73010c170b0c56eb0c246b03644b03575f07e73f07d60e07f5ee0334160803f60415660c354604015400a1570c01530ce1590ae55b0bf5550cd5530ad40b0be4050cc4030ac6030bc5fd0cb5fb1507520bb74c0ca74a0d145e0ba4580c94560d205800f2fd14f05701c05d08100400846801245a02a00301a75c02574e0160aa0030ad0102fb14e2f914d2f714c5b90d05ae14b5aa08d5a814a5a60cf1ac0041b100c15b0090b100d00901915d00b00700793300120402335608230301705b00e98702b4bf0274bc0054b30b94ae0064ad0c84ab03949f0130af0027f0000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294626304 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294626304) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294626304 12 c_Sw_m5s3_4294626304 (by decide +kernel)

theorem lb_m5s3_4294626304 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294626304 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294626304 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294626304

def f_m5s3_4294638592 (x : Fin 5 → Bool) : Bool := (4294638592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294638592 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e800000000001220097cba5b2c95800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017800000000000000000000001b8000028c0000003a31000000016e00000000000000000000000000000000000000000000000000030e00005d8000000000000000000e0006a0000000005b80000b6800013700000000000000000000000000000000000000000000000002ac00a40000000000000000000000000000000000000000000000016d3699cc80000000010669000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c0000000000000000000000000000000000000000370018c00000000000890000023002fc00000000000005a8000000000000000000000000000000000000000000000000000000000000000000000000000000000022200000880000002f800000000000ac000000000000022000000a4f18a3be24ec0000000a0000000000000000000005700000c500000000000002e600000000000000000000000000000000000000000000000000000000000000000bc800000062000000000002a8000000000000000000007080000000030c000000001b20000000000061000010b3d86c28130904420008b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c280000000000000000000000000000000000000000000000000000000000000000001840000244000000000000000000000000000000056800005e800b6311e11cb40000001bc00000000000000000000000000000000000000000000000000000000000000000000008c002c91536000000000000000000000000000584d15c880000000013a000029e00000000066000000000000000000000000000000000000000000000000000000000000000000000000b20000000000000000000029c000000000000058c000000000000000001ac00005152c954a24d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f60000000000000000000000000000000000000000000000000001c60000000000000002d600005a80000001f5cce90000000000000000000000000000000000000000000000000000000000000009a151c40000000000098002cd39672959200003680000b7800014700000000000000000000000000000000000000000000000000015566800000000000014a0000000000032c000000000000064000fc3e2b0cc648f0b074100e0b8143206,
0x100000000000000000000000000000000000000000000000000000000000000000490000000003040000000000000000000000000000058d6000000014400004f0022a006f8a000000000282dd0000000000000000000000000000000000000000000000000000000000000000000176000027001140000060000000000000000000005e000009d0044c0000218000000005655e0000000000000000006a000000000000000000000000000000000000000000000000000000000000000000000000000000162000000000000000000a8800000000000000000584000000000000000001ae000000000c77a802420000426140000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa00000000000000000000000000000000000000000000000000000000000000000005dc000000002f800000000000000000000005b000003059c0000000000000738000000000fc0000000017200000000000000000000000000000000000000000000000000000000000000000000026a0000394000000000ab310000000000000000003080000e40000000b83e0000000005a0fe000000000005300271460000000000000000000000000000000000000000000000000000000000000000000000000055e92cf0000000000052c0000a60000000000010a0000330000000000000000001940000000001c001880000001208000002ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba00000000000000000000000000000000000000001640000000000000000000000078000000400000000000de00000020a00000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000003f000000000000000000000000000000350000208007f001f40036000000000000000000000d6000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000007e8000000a9000000000000000000002be00000000000003ec00006c00000000000000007c8009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0000097000000000000000000000000000ae00160000056c000000380009f9380000000000280000000000000000000000000000000000000000000000000000000000000000008f800b8000026000000000000000000000009000254004c800000000000015e00002ba00000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e000000000000000000000000000000000000000000000000000000000000000000000001650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008618c00000051000000000000000046a331c8c46c0000a11940049830000000000000000000007707842311488435d40000000000000000000000000000000000000000000000000000000000000bc723a1c0dc84753a1cce4719f4f6793b504a6512692c8c000000000000069345aad069b6c965f2e99148a1c3288bd0280c0c0400003c4548e038100000780541a1800001e61f0d03ed2007a0040034000000000000000000000000000000000000000000000000000000000000000000000000000000000bd00000000000000000000000000000000000000000000000000002680000000000000000000000001e80000000000012000000000002080000000000000000000000000000000000000000000000016000000000000029c000000001de0a00001dc00001300000000005c00003b6e000000000000000000000000000000000006c00003b29a0000000002c003d9d62b00001d4037b801f084000000000000015268000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000005fc00000050cce000000000000000000000000000000014d66000043c00004000000001288000000000120005a0000000000000000000000000000000000000000000000000000000000000000021c00002040000000b442000000000000000000a886800017400000002413000000000002e46d000000000000011ac1568000000000000000b8800000000000000000000000000000000000000000000000000000001167a0000000000000000000054c00000000000004494800000000000000021cf35000000000c79001804a550000117000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030600,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294638592 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294638592

def c_Sw_m5s3_4294638592 : List ℕ := [0x100144704d4840aa46801d45e02645a03420400773b0a97780a862806761206675c02475202c6020206000a774e0235fe0252070872030132010121ff0111fd0101fb00f5b90305a606535608530301405b0179870294d80334c204c4bf03c4bc0084bb0404b200a4b00a64ae0094ad04b4ab02d49b0022090067f00009db0e90005eb1b01ad0ab05c0471385570601580161570640080050051370030471530976a213615509869313515d0193f201a9330012040070070a52a70992070872030132010121ff0111fd0101fb00f2090069db0e90005eb4074022a92a42a215a04713455a13340a0216020200aa0040b106200806315601615509815309769313215904a15d0199330012040072070870ad0492030132010121ff0111fd0101fb00f4b200a49b0022090060af0037f00009db0e90005eb4022a72a42a215a0990a45570604060285fe0250aa0040b106200800500506100304700700e3f201a9330012040072070870ad0492030132010121ff0111fd0101fb00f5430324ae00949b0022090060af0037f00009db0e90006925eb2a415509800500506100304700700e3f201a9330012040072070872030132010121ff0111fd0101fb00f0090485430312090069db0e90006925eb2a21530970161550a415304855706000800500304769313100505f15d01900700e15905e1570a36b60a20009324164073f32a52a215a09613055812f00805d1520161550a115d01915905c1570a00009324094043f32a315a09012e2aa01c2a912d2a712c2a512b2a312a0006d02ac08e1292fe0152fd09e6fa09c70809d2f91282f71275ab0990580180570272fb09f5b903b30301405b01798702900046945b3001ab05c08d05b2fe0152fb1266fe09b2f91252f71242fd09e70809d05801805702f5b90465af04430301405b01798702900046945f3001a905c05b0962fc0152fb0982f909770e1232f71225bf1212ff05b6fa09c6fe09b0580180570425af09a5ab04330301405b01798702900046f45f45b3001a705c08b00d1ad0301af0451a90441ab0991a70435b80275ae02f5aa04205601805d08b0591202f70901b10892fb0986fa11f2ff05b2f90976fe11e2fd09670e11d6e611c1b300c05b01798702900048546945f45b44643141b40b4073f330108911b1aa00d1a711a1af1191ad1181a91171b300c9870290002fe2fc2fa2f82f61b005d08b1165d411505c02e9870290004854313011b10890152fd0392ff03830102e2fb0372f90362f70411b000d1af05a1a70595b91141ab0585af1131ad0571a90565ab11246911145f11045b10f05801805708760d10e60310d5ff10c05d10b44610a0b003a3560853030141b300c05b0179870294bc0084b200a4ae0097f00009db0e90005eb2070870152fd0392ff03830102e2fb0372f90361b000d1af0951ad0941ab0931a90921a70915961092f70906e61083030141b300c98702900044705c05708708e34b08534d08734f08935108b35310735510620610598702935908d9db0e90003560850072030132010121ff0111fd0101fb00f5ea00b0b00040ad08f75a1040ab02374f10335208e3551023510ed34f0ec34d0eb34b0ea3571012071002050019320294bb0404ae00949b00235908d2090060af0037f00009db0e90009870290072030132010121ff0111fd0101fb00f5ea00b0b00040ab02475d0ff0ad08c74a0fe20500193202920708b4bc0084ab02d49b0022090060af0037f00009db0e90009873510ed0072030132010121ff0111fd0101fb00f5ea00b0b00040ab02374f0fd0ad08a7420fc2050019320292070894ae0094a303549b0022090060af0037f00009db0e900098734f0ec0072030132010121ff0111fd0101fb00f5ea00b0b00040ab02c7530fb0ad08873e0fa2050019320292070874b200a49f02b49b0022090060af0037f00009db0e900098734d0eb0072030132010121ff0111fd0101fb00f5ea00b0b00040ab02374f0f90ad08673c0f82050019320292070854ae00949d02a49b0022090060af0037f00009db0e900098734b0ea0f77ef0f67ed0f54460f43f60840060f305a0f27f100249a0f19320299860f00ae0ef7f30ee7eb0ed7e90ec7e70eb7e50ea7e30e90009db0e9,
0x103745906b5fa0ad46b0b14120b83fb15674d06c40204105801805702375f0b26b20b669b1555fc04f40407e5540d954b15441402260c01f0aa0040ad05260e06d41605f6b60db2aa01c2a90da05d0361b102e0b100b2a704a2a305c2a505e2ad01e00901b5eb01a93300154303d3560853030141b300c05b0179870294bf03c4bc0084bb0404ad04b4ab02d49b0020af0037f00009db0e90003f220515900502300d1ad0301ab03b5b802746801d75c0241af0451a90445ae02f45e02675202c1a70435aa04245a03474e0233560851b300c9870294bc0084b200a4ae0097f00009db0e90001b00ab05702300500303e00507e00901b56507c5540d954303d1580371550393f91535f11527401514300684080ab40504f5fd06c74c06b4580ae44c1503f50d85ed14f6280676000a75a814e59c14d73c0d741402240a02140602800700e4480d660c01f6020205fe0259330015980d53560854d80334bc0084b200a4b00a64ae0094ad04b4a114c49d02a7f00009db0e90003fa3f22051a70ab05903714b00400500714a54814900305400901b55b05354303200040b3f83f215503901615705515303154201b0080050051480030b769a14715b0d46a70d32a603715d01900700e0009324314094073fa3f43f215815403701b00805d54303115201615b0d22a203715703915d01900700e0009324094073fa3f43f22a61581540370d12aa01c00901b2a90d02a50cf54307d15a0161530372ad01e15d01900700e0009324073f43f22a62a21581561540371465531450040050070a500303e00901b56507c54303d0004154023f215904106400800500307b0050ce5570cd54a0cc0004073fa2a61570060390840060050030540050cb00901b55b0535460ca54303200040b3f63f215503804800800500307b0050c95570c85440c70004073f42a215300603705a1ae00d1a70591ab0581ad0571a90565b90505af0ba5ab0bb46801d45e02645a03475c02475202c74e0230aa0040ad0bf73a04d4460c65970361b102e0b100b3560851b300c9870294bc0084b200a4ae00949b0020af0037f00009db0e90005ea05d0360951ae00d1ad0941ab0931a90921a70911b300c9870290005971b003602e05d0c65971443000152f70412f90362fb0372fd0392ff0383f307a2040072030c52010c41ff0c31fd0c21fb0c144704d60f0525fb0c05f30795ef0515ed07873b0bf0ac0040ab05b20703a0b100b3560853030149870294bf03c4ab02d4a303549f02b49d02a49b0022090060af0037f00009db0e90005ea1b102e0bc5b905041402205c02e20400730001546801d2010be1fd0bd2030771ff0761fb0752f70412f90362fb0372fd0392ff03875c02460c01f6020205fe0253560853030149870294bc0084b200a4ae0092090067f00009db0e90002061b10ab05b02e05d0503000155b80bc2ff0382fd0392fb0372f90362f70411b004746801d41402275c02460c01f0aa0040b11432040070ad0492070872030132010121ff0111fd0101fb00f3560853030149870294bc00849b0022090060af0037f00009db0e90005eb35404700d1ad0571a90561ab0581af05a1a70595ab0bb5af0ba5b905005c04746801d45e02645a03475c02475202c74e0233560851b300c9870294bc0084b200a4ae0097f00009db0e90005eb1b00ab0470152ff0742fd0732fb0722f90712f70701ae00d1ab08d1a905b1a708b3010894840aa44704d73b0a97780a846e0b97621421ad04743006841a04e40a0214060283f201a46801d45e02645a03420400762806761206675c02475202c60202074e0235fe0252070872030132010121ff0111fd0101fb00f3560853030141b300c9870294d80334c204c4bc0084b200a4ae00949b0022090067f00009db0e90005eb1b00ab05c0471411580161550981530481570640080050050b80030b76b20b66a706f6930b52aa01c2a70992a90472a50964130b460b0b375a06e4661402a309070613f15b13e41706d60f0b275e0b146a0b070a0af2fe0152fd13d2fb13c2f913b2f713a40504f5fd06c74c06b4580ae5a81394030ad5fb0ac74a06a4560690580182ad01e15d01900700e30108905702743006841a04e40a0214080ab4060283f201a933,
0x14ae0094a303549d02a49b0022090060af0037f00009db0e90005fe0090872060072030132010121ff0111fd0101fb00f2050012090069db0e90005eb0050610040056930b500303f2aa01c3f20232a90da2a704a2a505e2a305c54303d2ad01e00700e15801493300100901b15500c00020500108143108200400500303f3f201a6290836d008e5ea00b0b000c5430322ad01e00700e93300100901b4d803349b0027f00009db0e900020515500c0e72a801c2a71872ab1866b40e66aa0e441402240a02160c01f6020200aa0040ad0515ee0e03f60cb00400500300c2a51852a30a15650e855b0535460ca2ad01e00700e93300100901b4bc0084b200a49f02b0af0037f00009db0e90002051550b000c00d1af0451ad0301ab03b1a90465ae02f5b802745e02646801d0560187520801a703475c07f05902405d0361b102e60302140b0540ac0040ab01f60d02241503e5eb01a3f303f5650e855b0535430323560851b300c05b0179870294bc0084b200a0af0037f00009db0e90002051550b000300c0153010df2ff0742fd0732fb0722f90712f70707080de1ae00d1ad0301ab03b1a90465b802746801d0560181a703475c07f0590240ac00405d0361b102e0b100b0ab01f5eb01a60d0223f303f41503e0020050050285650e554305515601615303155702c15d01915b03800700e00901b9330013560853030141b300c05b0179870294bc00849b0020af0037f00009db0e90002051581540141841aa00d1ad1835c61825be18147618046e0b976a17f76217e61b17d61304e1a904442317c41b17b1af0455ae02f45e0260560181a70347520800590240ac00405d0361b102e0b100b0ab0205eb01a6030213f303f40b05400200500503757317a56b0e255b0e154303100700e00901b9330013560851b300c05b0179870294ca1794c204c4b200a49b0020af0037f00009db0e90005562051530310d12aa01c2a90d02a70d42a50cf2a30d22ad01e00901b93300100020515b0380e36a706f4060282aa01c2a90e76b40e641402260c01f5fe0250aa0040ad0795f21783fa0ce2a70632a50a32a30a054a0cc0b10836280824300816d008e2ad01e00901b9330015650e54d80334bc0084ae0094a30350af0037f00009db0e90005562051570050281776ba1762a801c2a51752a70d341a04e6120662ab06f6aa0e46a60e340a0214060286020205fe0250aa0040ad0785ec0d83f40c92a305d5440c70b10836280824300816d008e2ad01e00901b93300156b0e255b0e14d80334c204c4b200a4ae00949d02a0af0037f00009db0e900055620515300503707d15a01615705515503215303154201b1590233f307a5eb0473551740b106215d0199330019db0e900020500901b01615b07d15705515303154201b00800500307b4060285fe17300503774f03440504f40117255702c15503845b04241706d5fd1715f917040a02160208075302645f02f0560181590230590243f307a05d0361b102e5eb0495af09a5ab0432ad01e15d01900700e3f70e093300160f0525ef05135608505b0179870294bf03c4b200a4ae0094ad04b4a916f49f02b49b0027f00009db0e90002051a70ad03416e15201615904a1570632a601c2a916d2a316c2ab0db2a50a200916b15b16a15516915d01993316855507e6a51676b705f5671660004164044002ac00503716515a0161570cd1530c800055715c15815402c0152ff0742fd0732fb0722f90712f70701ae00d1a71643010df1ad0301ab03b1a90467080de5b802746801d05601875c07f0590240ac0040ab01f60d02241503e00200500502356507c00700e05d0361b102e0b100b9330015eb01a00901b54303d3560853030141b300c05b0179870294bc00849b0020af0037f00009db0e90003f22051590230dd1ae00d1ad0651ab1631a91621a70d55b70dc5a706959f16159b1605990d646706e45706a44f15f44b15e4490d775b08f74b08c74308a73f08873d0863560851b300c9870294bb0404ab02d4a303549f02b49d02a7f00009db0e90001b00ad05902409f2fa0152fd15d2f715c30115b2ff0af2f915a1aa00d1a91591af0dd5b70dc46706e75b0b36f91581ad0655a706945706a74b0ac70b0b05bb15760a0b41a7,
0x10072010be1fd0bd60c01f6020200aa0040ad00c2030771ff0761fb0755fe00920703a0b100b5eb0052050013560854bc0084b200a49b0022090060af0037f00009db0e90000000c42000071fd0c25fb0c05ef0512030771ff0761fb0755fe00920703a0b100b5eb0052050013560854ab02d49f02b49b0022090067f00009db0e90000ad00c0c52020071ff0c31fb0c160f0525f30795ed0780ac0040ab0252011891fd18820703a0b100b5eb0052050013560854bf03c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294638592 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294638592) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294638592 12 c_Sw_m5s3_4294638592 (by decide +kernel)

theorem lb_m5s3_4294638592 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294638592 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294638592 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294638592

def f_m5s4_4293983232 (x : Fin 5 → Bool) : Bool := (4293983232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4293983232 : List ℕ := [0x19c0000000000000000bb000a60000000000000000000000345003440000000000d04000000000000003da000000000000000000003685adb9680031c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb000001e80009400000009d000000dd000005bc00a68000000000000000c70036f0740006273002720027100000001fe0000000000000000000000000370370001200000c6c0000000000000023600000000000000000000000000020a00071000000000000000000000017700000000000000000000000004608e00056000000031a00000000006e0430002c0000000000000000000062e00000f10000000000c64000000062ad0000490000000000003180000021c88dac001f43e0703d06c3c0038000086534000000000000000000000000000000000000000000002230000000000000000000000000000000000000000000000022400000000000000000000000000000000000000000000000000000000000000000000000000034c000016d4c40000000002250000000000000000000000000000000000000000000000000000000000000000000232000001991f3096a1885d00000001410010600000a300000000000000000000000d34000000000000000000000000000000005e6b698e06afc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348e90030a3fc00000000030ee80000000000185001be0011e1e4e86186b36c9f000000000000000b3c000000000000000767580010400f53d3000000000000000002340000000000000000000000000a2c00000000000000000002d3001c500000002cdc180095def95a5500000e0692b6978001c34c04e00000ecbbcc1400000009dc0000000002d498800000000032d000006f5951309b364b3318855eda900104aa4ac6dd3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700000000000000000000000000000000000003d0000f243400000000000000000000000000000000000000000000000000000000000000001ba001c02ba381707500000003a1000004d174000000000000000a18000000000000000000000000000f5432300722b497000000000000000000000000000000000000000000000000000000000000000000015ef2f8624e120035d0000000000002c10022d001b0248382ac6f000000000000000001b400000a86191229500000000000000000000b2eca000000000000208a8c00000000000000176002a20000000000000510000000000e0d034de96d2d5500000e0b4a002426ce400000000000002a7001b200000d89255410253d4e0026e77dde7758c00000000000000000000000008a400000000000000000000000022a00000000000000000000000000000000000000000033b54687000008ac000000000000000000000000000000000000000000a163f2e19a000000000070bb0000000000000000000000000000000002670000000000000000000000000000000000000000000000000000000000000033a9f1ff00000000000031100309cc07ccbde000000d0000002910033246ded0033100000000000000000000001a2d5000000000000000000001947b25e64d920000000000204000000000000c071d0000000000000d8003277726b9a9db9409a0645f2c42401808030160280d,
0x10000000000000000000000124000f300000000009340000000002c800000000000000000000000000020400000000000000000000000000038e0000000000000000000000000001a6cda9c0000000000001c600000001330028a00000000000000000000001f3002a0000000000000000920000038d0029f00000000000000000245000820036300000c5f16c5714c4f1200326ad0009ed164551444dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035400a3400002bd00000000000000000000000000000000000000000000000000000000000000000000000000000000003760e80041400af000aec00001700023b002ce00000000000000000000000000000000000000000000000000000000000000039905bf001106e4000022c000000000000000000000000000000000000000000000000000000000000000000000000000000003d80049b3700000e240000000000000000000000000000021a0a000562beb7e76b7800003b8001fa0000000000000000007759d00ce4003d000000000000000000000000000000000002d50029000000003a5000000023a00000000000000000000000d4aadf4b77c6000cc003c50016cdcfb4d6758d5f5600000002ba003a90000000000e2000002dc003adf1c000000000000000a0636795f5bc911bb5a552003237d5e6c8b21c831f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f5cc000029900000000000000000000000000000000000000000000000000000000000000000000ee2529b150001cd5c0023d6bd63000000029e0028200000000000033e00000000000000000000000003388d83294a4c0000000000000000000000000000000000000000000000000000000000000000000590d0003be0000000000000000000000000000a41e02b6d480b5d5b0033d0000069400cfc000004fa740028c0000000000000000000000000000000000000003650000000000000000036400000003a684c0000162000000035c6b800b4bd95875b003aaf0243f040000000003ac000000000000000001f0ae76c003bd00000002ffbfafdbf2fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308001d8000000000000000000000000000000000000000000000000000014760fba00000000000000000000003420000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f800000d1c000000000000c34000011c000009a000003070000000269000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7749d073a58000c8001202850e2240000000000000000000000000000000000000000000021c00000000000000000000000000000000000000000000000000000000021d000000000000000000000000000000000005e8000000000000000000000000000000000000000000000000037d000002bc000b40000000000000021e00000000000000000000000000037e00000000000000000000000000037f0000000000000000000000000000fc000000807405000,
0x100000bb400704b95c400000000000000000d40000000000000000000000000000000005000000046a3e2eb65d400000000000000000000000000000000000000000000000000000000000000000000000000039c00c2c0043c7b8bc00000000026c00000e7cd100000136ac523b50c05800000000007efa7ee400000000000000065110b687dd5000000000000235000000000000000001a7d3fc3000000000000000b45c4f0800000007d8000005752fa2dc654f4ab7003555c859e1374b6000ec400002c69e333003040000000000ebdee00000980000c4007908a38400984502dc00000004a8bfad735cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b60000000000000000000000000000000000000000003d1000004ec0000000000cf00000000000000000000000000000000000000000000000000000000000000000000c1ddc0029fc9f2000258a900000000008f107b5800000000000000000e8f4600000000000000000000000000015a11400240bc16c002453d00000000000000000000000000000000000000000000000000000000000000000002c0000005ac000000042ca5838000000000000000000006459bc423d445976914c6e0000000000a0fa8858000021b42000000271fdaa00370000000000000237000000000000000000006936700000000000000000142d9800002aa000000023918c0000000dc92d002b8d688ba96e0003ca67c005f3ab8500000000003bf00000eb9b1000000000038aee001f2cb800db50c0d40065c00990e03240000000000000000000000000000022600000000000000000000000000000000000000000022700000000000000000000000000000000000000000000000000000000000000000000009fc0000000001270022800000000000000000000000000000000000000000000000000000000000000000000009f9b68f800d846d000000000000175000000000000000003430000000000000000000000000000000026600000000000000000000000000000000000000000000000000000000000000000000000000000000000000033800000a000000000d81f7000000000000000c4000003b376400a630f00000860fe0000000000eedf90000000182644000020fd7800000000000000000000000000000000000000000068c000000000000000000000000000003026400000000cf00000000b6c0000000000a80000000300c780000000000000000096c000000000122000000000037eeb6100000000469e1001e531400484007c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c00da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0006b4000000071c00000000020100000000000000000000000000035100000000000000000000000000000000000000000000000000000000008c001600000000252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394004e400000000000092400000008c000844000000000000000000000011c0042400002510024b00246001fc002a4,
0x100000003a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002090000000000000000000000000000000000000000000000000000000000000000000000000eaa119900000003d60000000000003d700000003d800000000000000000000000000000000348d2400000000000000000000000000000000000000000000000000000000000000000004e8000000000000000000000000000003cf0000000000f380000000f3400003cc000001819e1b13f3e101000000bde30000000000000000013e4bce4551534b800001a0a5da86612800000995d360546bd98f9e800000000000000000000000fc67bdef893a4c92a472a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000046484731cb729c96019ce7b9de72c49d79be6b9981f2cb1f8bb0f2b0038acaac5ca728002810000000000003247a9e77a58e7a1363b0eb48d59d4e8e7ae0d148b53b725a9b6a00000000000000076a5f9765c96a6d745cf734be2749c9f65978af3bd02a03ef500ef9be8f70a417002e74440593cb002c00002e82642305400002e9040020240050eea0d00401c000017e0040004c0000000000000000000000002af000000000000000000000000000000ab8000000000000e5c000000000000000000000000000000001f800000000000000000ab4000000000000de400000000000000378000000000000000068000000000000000c3bc0000000000000d30000000000000e5000000000000008800000000000000000000000000000000000000000000000000000000000000084000000000000000001a0000000000000b980e00000002e5000004a40000000000000780000000b9233000000000000000288000000000000b300000000000000cc0000000b8c3600000000000004a00000002e20ec0000000b8411002f1bbef2184000000000000000831a80000000000000000000000ac4000000000000000000000000000000000000000000ac8000000000000000000000000000000000000000398000000000000000000000037a0000085c00000006855facc000000000000000000037b00000000000000000000df000000000000000000000fa000006b0000000012c5500000bb000e59ab80c00000000000000000003520000000000000000039500000000003e400000c42d0ba000000000000000000000000000000000000000000000000000000000000000000000000189000003bc0000000358ca528000000000000001385751d000003c00000000098400000000000854007f4000000052400000d71a4bd000000000000000e4c00b240000000000000039242a05000000000000000e4400e40000000045c000014532e0b00000002b00000038c95808000000062000001123f78f0000000187000005fc9eaa0000000007c00000b23366f00000674000000094cdec0d96530000000000000000000000000000000000022000000000000000000000000000000000000000000022100000000000000000000000000000000000000000000000000000000000039800000005b89800000000000022200000000000000000000000000000000000000000000000000000f50000010b75c30001782e,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1ec2d3b8500000000000000000000002890000000000000000000000000000000000000000000000000000000000000012c4ad9ba200000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d5568c4000000000000000000000000000e300000000000000000000000000000000000000000000000000000000004c80000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4293983232 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4293983232

def c_Sw_m5s4_4293983232 : List ℕ := [0x15bc18a5ba1898a624d7e50f97fb0607d111c7dc0f87d31497d51887cc1487c41167c01877be1863690331bb0030070060b505f10a03e46e24626b0220b3014c7111064c01263601962f02162602062406762200d61f01d61703261304961103aa26000cc72e0000bc45b93672c111930b0b00150af04f78e11e76709a0b3014c711100005e05b92650b42530150b11470af04f77a1857670d80b3014c711100005cc5b92630b425230a77e3090b00150af04f7670b20b3014c711100005d05b92610b424f0150b11470af04f77a0da7670c50b3014c711100005cc5b925f0b424e0150b126b0af04f77c1847670840b3014c711100005ce5b925d0b41d2099417118415083419098c7111000041241040e40c40a2690b41800071b71db1b526a1b32691b11da6ba18300400c0031191b91d90091451bb0030070068691d650c04b000bc47673672c126711926552c2626da2667861d30ae0150b114777a11d5201d86cf3081b80071b51d21b11453631d789830735f26887b3061b72641b31805cd0c65d80d97d111c7dc0f836518236126710a03e89014687d11b0b50f746e2460b3014c7111062f02162200da26000cc72e00003672c12671ba0091450071b92661b51d21b11456db2651b72641b318000800c0031198691d636605e3652e23632e136124f35f24e5143055103040052638a624d3690331bb00300700654b08551c1d552c26250c04b50e261bc502826602326924b76e25376a3037a530226509a2630d82610b225f0c525d0847761d47861d376604f91426076825f0ae0150b125226b0220b3014c711100009535f65d95c95c15bd5bb5b90b424b0071b711a1b11456cb1811b51d21b318000800c0031191bb0030070061b925e8691d1000bc451d50d36536236035e0042e23016c225d1b40071b11451b318000800c0031191bb0030070061b925c1b71d08691cf000bc451550d36336035e0042e13006bf2ff1b20071b114500800c0031191bb0030070061b71ce1b509c1b925b8691cd000bc451150d36135e00424f25a6bc0d700800c1b00070031191bb0030070061b92591b71cc1b509b1b3258869257000bc450f50d35f00424e2fe36605e3652fd3632fc3612fb35f2fa0008a636824d0994171184131cb4111ca40f1c940d1c840b17f415083419098c711100009152690b424b02326509a2610b226325625f25525d25476604f76e2530ae0150b12529522492692f95c01172c00b02bb03d2b901b2b703c2b501a2b303b7c41167bc01e10a00b1070b11050822bd00226702896a0819a90c42bf00ebc400446e24626b0220b3014c7111064c01261703260f0102c30af10900aa26000cc72e0000c1b5f65b90b42492f84160994150f6bc400441311541111440f11340d11240b1c7419098c71110000c1b95224924f46724d4692f746524b46b2f646324946124646d0662c02f5c7111047124ecc72e000046e2460b02bb03d2b901b2b703c2b501a2b303b7bc01e10a00b1070c310502598a25197f25046824f46b2f42bd00246d0292bf00ebc4004c1a1102c12f346f2f24612e14632e24652e34672e462f02162200d60f01047124e2c30af10900aa26000cc72e0000c711100b02bb03d2b901b2b703c2b501a2b303b7bc01e2bd00210a00b2bf00ebc400410504a1070d6c1a1102c124d9931c697a24c63601961f01d60f0102c30af10900aa26000cc72e0000c714672e40b02bb03d2b901b2b703c2b501a2b303b7bc01e2bd00210a00b2bf00ebc4004105025107144c1a1102c124b97f24a9721c562200d61703260f0102c30af10900aa26000cc72e0000c714652e30b02bb03d2b901b2b703c2b501a2b303b7bc01e2bd00210a00b2bf00ebc40041050d5107111c1a1102c124998324896e24762602061304960f0102c30af10900aa26000cc72e0000c714632e20b02bb03d2b901b2b703c2b501a2b303b7bc01e2bd00210a00b2bf00ebc400410502510717ec1a1102c124697f24596c24462200d61103a60f0102c30af10900aa26000cc72e0000c714612e12f1a232f0a252efa212ee5622ed5de2eca270c26342eb50c2ea05c2e90b22e81082e700617dbc4004c1a110c702e6a292e5a1f2e4a1d2e3a1b2e2a192e1a172e0000cc72e0,
0x102f0b105692927591c0cb0b3014c711100005cd5c040f0b41d132b26402326332a26132925f32825d32726917f26727426b022c7111000040b0b41cf0071b51ec1b91931b71eb1b31921b11916ca1906c218f51d0115150557cd0687c50ca10600b1050697fb08854b0346f818b0081831bb003bc50022bc0af2b925e2b525b2c103e2bf08746e24664c01261f01d61703210900aa26000cc72e00007bc56350d10a1cd1838691cd00400c0031e06bb1da3690331bb003007006000bc450d00818326d1b80071b71de1b51dd1b31dc1b118b0006f81ba18b1d636605e3651d13631cf3611cd35f2570008693681cd3261b80071b71db1b526a1b32691b11da0006bb1ba1da18040b17f26818e41732541311541111440f11340d11295324b5f70c75d80d95c80db5c01175bc18a5ba1895b80867fb0607dc0f87cc1487c41167c01877be1867bc01e0b505f46d066c7111064c01262f02161f01d61703261304961103a60f010a26000cc72e0000c1a5a12c12be10b26432420800521300120d1ea20f12220b0b421118d000c1a3b720605e2633233be0183c100f3bd1e93b91e83b718d3b51e73bb1e6000c1a21105e0b00b02bb03d2b703c2b303b7bc01e10a26360f0102c30afa26000cc72e00002c02be2bc2b82b40af0b02bb25f2b725c2b325a2c30afcc72e00002c02be2bc2b82b410a2633223be0183bb3213b93203b731f3b531e3bd1e50008fc54b3c026231d6bf31c00800c0051210030fd6cf1df6bc0d700052151050e1b100626131b7dd0b310600b10503f7d127262f02162200d10900aa26000cc72e00002bb10a25f26f7e405410400b1070687cc31a63601961f01d10900aa26000cc72e00002b910a25e2717d003f10400b1070ca7c431962200d61703210900aa26000cc72e00002b710a25c2737d40c910400b1070fc7c031862602061304910900aa26000cc72e00002b510a25b2707d003f10400b10709d7be31762200d61103a10900aa26000cc72e00002b310a25a0b02bf0872b52732bd0172bb2722b72712b32702b926f7bd26e7d40c97d003f7e405410400b10b1c746b31646931546731446531346331246131156218c9a81e49141e35f60dd0b00151070b10af04f96a08146e2460b3014c7111063601962602062200d60f0102c30af10900aa26000cc72e00007a57665b952050c4172c00b41c712046c02e5a111f2be0b02bb03d2b901b2b703c2b501a2b303b2bd1e27fb0607bc01e64c01260f0102c30afa26000cc72e00009a946a4684664644624602c010b1c70150b10dd0af04f7a408576704b54a0c850d1e000200c00525c86925b36114735f1e100925a26602326918040b1c76d031041311541111440f11340d11226525326325225f24e25d1d226124f95324b3671195e10fb5f70c75cd0c65d80d95cf0dc5d10fa5c80db5c01175bc18a5ba1895b80868a624d7e50f97fb0607d111c7dc0f87d31497d51887cc1487c41167c01877be1867bc01e6f818b6bb1da3690330070060b505f10a03e46e24626b0220b3014c7111064c01263601962f02162602062406762200d61f01d61703261304961103a60f010a26000cc72e0000bc42c11b11470071b926d1b71de1b51dd1b31dc1b118b6f90df54b0857a50dd0b00150af04f1bb00376704bbc502850d1830b3014c711100008a78686ba5f65b92670b400525c05e3651d13631cf00086936836636035e25b00c0051830031e050c04b76604f0ae0150b11470070068691cd0b3014c71110000bc46d16ba5ce5cc5bd5b936135e2670b400814730f00200c00530e52330d87e30c87c26777d26b52111d77b1470006d15ce5cc3612670b100800614726176825f50f25a0ae0150b114777a11d5201d86cf1df6bc0d70b3014c711100005cc5bb2671b10b400925a25e36405e36325c36125b35f259369033000bc43661b925926c36405e3690330090de35f1cc3611ce3631d06bb1db000bc450c3661b71450071b71de1b51dd1b31dc1b118b6f90c800200c0052631b91d900914554b0857a50dd0b00150af04f76711926602326918041311541111440f11340d11240b1c726525326325225f24e25d1d226124f95324b5e10fb5f70c75cd0c65d80d95cf0dc5d10fa5c80db5c0117,
0x110b19d64c01261304910900aa26000cc72e00005a05672bf05f1d70af2bf11f2bd07c2b901b2b501a2c105f7fb0607bc01e10a00b1050821070b19a90c496a0815f719c5b80307a408576704b0b419b26602326528825d28725f19a26312b26112a2690835a012954a1f446e24626b022c7111064c01260f01010900aa26000cc72e0000c1a8fd50c4164153bf20f05b1d0348206005209347213001c1b004000bc43be21020e20c20a1b51ce1d736205e36134689827e36518289027d3671f788027f00400c36903300700600312635f1e16eb2866e31996d31fe000bc453d5355251b10081cc1d9366259000bc41b900819600520928520706e73534572406d0581925751fd7cf1fc57601c58734497c1fb2be0af5ca1fa8e22812bd3439261f953034251e1f888c34100400c21328036605e00306cc1b0043690330070062b925e2c103e7d003f2b53403be19335f1cc3611ce36526c3631d06e32846cc33f46e24662200d621128a26000cc72e0000bc47e27e053541521020e20c20a1b710a1050b1008192001212005c1b004207198209283000bc43be21020e20c20a1b719333e3b61972080052071273b533d05e00905b2828d033c05d0088e2281213280000c1a57453151f3bf21020e20c20a05819233b00400c0031266eb33a6c225d00053d5141b500800619125835e05e3671f73631d736518288027f89827e89027d00400c3690330070060031f636127c6eb1506e30b76d327b000bc453d5355251b300818f3391b40071b91931b31921b11911b711a6cb18151c3386d33376c218f9241eb5241255151f341409941725710b1e246b1f000800c0030c80050df8a624d6f818b3690331bb003bc517d4133369a81e40071964651c597333540b1cf0b51f540f0cb76f14a91d05646e246419098c7111000098392d7665f75c054a46641040c1060b117d00520f12420d14f20b10120914e20714d2111007100e105e00905b26505925756309f9150895b926750c0de00800c0030c80050df5a00a021300105d0088a624d6f818b6bb1da2be0afc1b0043690331bb0032bd088bc517d46b1f07fa0690071969a81e410400b2b925e2b525b2c103e46e24664c01210900aa26000cc72e00007665f754a41710a1060b40b12572573bf1f48fc3342110b005f0b674e33350c0de00800c0030c80050df8a624d6f818b6bb1dac1b0043690331bb003bc517d0071960005b85a154a46a2bc0b105925718c5631dd9141e396a08146e2460007665b950d41710a1060b12671eb1b60071b507b6ce1ec1b91931b31921b11916ca1906c218f00800c0030c80050df8a624d6f818b3690331bb0030071965151f3bc50f651d0ff00092491c54a4151eb1205a111f46c02e2be0af2bd1e22c11172b901b2b501a7fb0607c41167bc01e64c01261703260f010a26000cc72e00009a99835c046a46646410b1e227676b33225e0232630407770b55c91235bd1f297b0d696f11146e24626b022c7111061f01d613049a26000cc72e000092591926826626426025c1070af2663311b80071b51ec1b13301b732f1b332e0006ce6cb1ba1ec27941527a26714c9521957a414b0ae0150b12572110b005f0e171132d3bf1efc1b0048bf1f10b3014c71110000bc45f75b856254a50d46a2bc0b405b2652792671944152787670e0915089000bc45b850d46a3be2bc2100b12570071b51ec1b91931b71eb1b31921b11916ca1906c218f51d0115150557cd0687c50ca10600b1050697fb08854b0346f818b1bb00310b06bbc500264c01261f01d61703210900aa26000cc72e00007bc2bd0091e012046c02e5a111f2be0af2c10dc2b901b2b501a2bd1e27fb0607d31497bc01e10a1dd96a0815b808991409f5621f146b1f08be1ef54b03450c0de6f818b6bb1da1bb003bc501646e24664c01262406760f010a26000cc72e00009a95cf4684664644624604173bf1060b105b0091de26e7bc1cd10400b60f01010900aa26000cc72e000096b56350d10a1061dd0150af0570b114a77b06a76e1ee0b3014c711100005cd5c02610b41dc0150af07a0b127777f0fe76a2760b3014c711100005d15bc25f0b41db32c7691ed0b00150af05777b09e0b3014c711100005cd5ba25d0b41d60150af,
0x17163b52101f00183bd02a3bb20b3b92933b72928d20528de09005800905b1543c100f05d008000c1a7165835795775723be3b421005e1541353bc1f120e1dd20b1f03b726320715420d04721300172107e000c1a7165835775723be3b421005e05b1540183bb0eb3b90ea20e1dd20d1e23b72633c100f213001207154000c1a7163be3bc3b421020a05e1f10183bb20b3bd02a8de08f3c100f8d208e3b9051731071725037000c1a5835773be3b63b420b05e05b1f002326512e2611532631eb0b41e43bf35b3b535a8c53592110b03b726305f12c20715471708a5690422be0af2672912bd02b51235841335741135640f35591a3544671c67c320199204a10400b1070e2c1b0042690832b925e2b525b2c103e97013225d04d46e24626b022c7111063601961503510900aa26000cc72e0000bc476c5bf41641525e10a0b105b1ef06256b08d7180507c520a20a1dd9721a520f12a20d1345c01dc2601e42130015cc0462631ebc1b00e97e02526908346e246c7111062200d617032a26000cc72e0000bc47164664164154103be3b63b42bf26625e25c2101061050b40b105e05b1e402a3bc0188d208e3b905172503720a1dd20d0473bb0a272107e8cf0265730367cd0bc97a12357601c5c80433c100f2130017d003f20f12b77604046e24662200d61f01da26000cc72e0000c1a7164163be3b63b42bf2682632101050b105e05b1eb3531b20071b12906cd1f851f1f99271fa5cb1fb97d1fc7ce1fd5742821b51a16c71a200400c51928f0090349211a654a17d5c52035c11a597720497320a8d01a47c82097c408d0031e33ba01856e1a356a0621b70e91b92083b905171c20771805020a00520d1e220913320f0313bd08c73710673105a8df0bb5890ba5830597e32027dd0b999020098a08b5241255201575de0b85d828e92c0e692804c40d20678c10578620577f0e877b0e776709a6f818b2640235d00e45cc0465f60c43c100f2130011bb0030070062690832071549820d597e0259a8082c1b00e46e24626b022c7111064c0126350c262f02162602062200d62112861b0a1617032a26000cc72e0000bc47164664154103be3b63b42bf26626226025e25c2101061050b40b105e05b1e427b1b20071b507b1b11fe6ce0fd6d21f60005255211ba1b81b60031e33523ba0183c100f3b928d000c1a3be3bc3b63b420d05e1e200c0030fd0051a26cf07b6c61a11b40071b71927e135198e3505dc34f5190707c92049762035c434e1b11cc1b318f1b919600903452001754a0882bc0af2bf04256808a7161dd21134d78a34c52412553c28c53410492c0e69440e593c0415d00e45e81565e006f7e32027c32019820d57d003f99a1a07fa06999204a10400b1070e29902009701322130016f818b20b13120f19a20d1555de0b85be058c1b0041bb0030070062690832b925e2b525b2c103e79713078f06178c28b77f0fe77228a76c12f46e246c7111064c01263e07d6360196350c263334b62602062200d61b0a161503510900aa26000cc72e0000bc441641525f10a0b105b19234a20800520715400071621221020e20c20a1dd1e30b00150af04f0b3014c711100009147665b90b41d90232670f726512e26115325f15225d12d2630e30b40150b10895b908196b1dd0af1955f60c49a808210400b1070cc7bc1cd5621f140b1519142788be1ef41311541111440f11340d11295327a50c0de00800c0030c80050df8a624d6f818b6bb1da3690331bb00300700626908346e24626b0220b3014c7111064c01260f01010900aa26000cc72e0000c1abc45a154a4164153bf10a05b1cd0f70b419b26602326528800800c05a0090030c80050df05f19f54b2623bd1e58fd1d025d2873c100f05d0088a624d6f818b25f19a26312b26112ac1b0043690331bb00300700626908326b022c71110000bc44164153bf20f0581d00af2bd07c2b901b2b501a7bc01e10a00b1050821070e29a91209702892c106646c18e2bf1d756619e7153495a10b656812c05e00905b1d050d18300903454a1f405d0086f818bc1b0041bb00374e103717102269083c7111064c01261503560f01010900aa26000cc72e0000bc48fd4164153bf20f0581d000b1050691070fc7fb0a07c01ff,
0x10296350c262602061703260f01010900aa26000cc72e000057246d3bf2bd21018229b56a06271805020a00520f0312091b22071b173105a7152137131b058315f56729f56529e98b0c397314496f11196d17e10600b10b01e7bd07c21300150d18320d0471051fec1b02900924dbc501672107e62f02161703261304961103a60f01010900aa26000cc72e000057246d3bf2bd21005b26900520f1af20b03720905b20707420d04772406d7380a87211a905800905f2572111f452229905b0263bd02a3b907f3bb0533b70723b515b8ce04e8d20a38e60ed51c26721300105d00857821057610852001758a1ac53401300924dc1b0299801377d215c97e0257d003f99204a7e405463601962406762200da26000cc72e000057246d3bf2bd1051fe00c00306c0050a76e30b76c00801b21825341f71b11f61b919650d18300700651302b50f04800924dbc50167c30947bf09d61503561103aa26000cc72e000057252546d3bf2bd1071821f66d31fe00200c0051216bc0d700052550e1b10080061f62653630bd35f09b36109c6cf07b1b40071b725d1b11cc1b318f1b91961bb00300700652402452001753c02cbc50027d40c97d003f7ec15e63e07d62602062200da26000cc72e000053551c2bd10500826708854b0347fa0696f818b10400b1bb0031070ccbc50027bc1e010b06b64c01260f01010900aa26000cc72e000046d2bd00924d00520f03120b05020905b20707420d04773105a7190627380a672107e05a00905f2572110df5633623bb0a23b91613b529d3b71600590958cf29c8c72128e51ae8c51ad58a1ac51d01158315f56b29b5150555330a551302b9921ab7cd06898b0c39731447c50ca7e31aa7c309496b0b110600b3bd29a21300105d00810b01e1050548e7093c1b0297bd07c7e50136360196350c262f02161f01d61703261503560f01010900aa26000cc72e000057253450c46d3bf2bd1f73617100e105e0b0000c1a56250c3bf2110df0c88a624d00200c0050df6f818b3690331bb003007006000bc454a0080c818236405e3671f789036088035f00200c0051a23630bd35f09b36109c6c61a11b40071b725d51d0115190707cd0687c910910600b10515e7ed02c53d26710b0f93690331bb0030070067e4073bc501663e07d63601961f01d61b0a110900aa26000cc72e000057253552546d3bf2bd1b81b21b000818200520b03720d04720f15d20909220721172406d7211a97280a405800905f2573bd02a2111f48d20a357a1385782105222995761085200179820d59801377d215c97e0257d003f10400b10706805b0267cc0118ce04e51c2673b92988ee35e21300105d0083bb0533b70723b515b10b0f9c1b0298e60ed7e407363601962602062406762200d61f01d10900aa26000cc72e000057253d53552546d3bf2bd1b81b21b000826703f10400b7d10171070ca5212657c405536109c35f09b3630bd5141916cf07b1b40071b725d10b0f91bb0030070067e4073bc500263601962200d61703210900aa26000cc72e000053d53552551c2bd1b81b21b000826729787d11b36605e36520f87920e00400c3690330070060030fd000bc46ce52552151c36236035e1b81b600826535d00400c00306c6e32846ca11a00053551c1b700800625d05e36109c35f09b3630bd1b400736520f36711b1b711a87920e87c2976cb1ec00400c1b91963690331bb0030070060030fd000bc46ce53252151c1b21b000825829620c00520b1a720919720712720f19f0003bc3ba3b83b63b421221005f25735c72720d05e0b0000c1a5795233bf2111f40183bd1e93b91e83b718d3b51e73bb1e62101543c100f000c1abc45a15835795775723be1b81b21b01541a821000574f0b620d29620f19f20712720919720b1a705e00905b0263bb0533b70723b907f3b515a0590903bd08c21300105d0088ce04e8e60ed8d20a38df0cd000c1a5a158357254b53552c52552151d3bf1f00071b51ce1b719320f10220d13620b2957161541bb003000c1abc45a15835795775723be2101b81b21b01541dd20b29420f03120d09172010773115972506305e1543b51f0213001000c1a7165a15835795775723be2101541dd21300120f15820d20c20b0ec000c1a,
0x102c54a0885340136f818b7d40c998013797e0257ec15e7fa0697e40541bb00310400bbc50021070c32bc0af98a15fc1b0292bf0a92b925e2b525b2c103e46e24664c01263e07d63601962f02162602062406762200d61f01d10900aa26000cc72e00005a158346d3be10a10800c0051b500321789014687d11b53525d3661451b61a11b11f650d1831b91961bb00300700652001752402451d01151907051302b50f0480091e0bc50027d00ef7d40ee7cd0687c91097c30947bf09d7bd0cc2bc0af10600b2bf0a92b925e2b525b10b1ac56336c9831388bf36b10502597f10857b10a5770528d70cf8d302a3bc1a22c106662602062200d61f01d61b0a161503561103a60f01010900aa26000cc72e000046d3be05e05913800520f12420d14f20b10120914e20714d71010b5621ac10a1a221118d213001c1b02900046d3be3bc05e0591a218350c07c00906bbc50022bc0af2bf36a2b901b2b501a2c10667bc01e60f010a26000cc72e000056246d10b1ac1a23b71ac3b51e721118dc1b02900046d3be3bc10a05e0591a23692060052130012092a520f15820d20c20b0ec000c1a3b521005e1e71931b61a13bf1ad1b11f61b919652001752402451907051302b50f0480091e07d00ef7d40ee7c91097c30947bf09d7bd0cc10600b10502598313897f10857b0a457706d1bb00300700672921172506ebc500220626320f12220d1ea20b0b42bc0afc1b0292bf0a92b925e2b525b2c103e8c416046e24662602062200d61b0a161503561103a60f01010900aa26000cc72e000046d3b721010a05e0591ac00c00306c0050a76e30b76c00801b20071b11f65240247d40ee98313857b0a47290922080051b51ce20b03772406d5761e72071b37232155752a31b725d5340135730f251d01151302b50f0487e41ab97b0d67cd06897d2147c30947bf09d10600b10504a9931ac1b919600924d58b09520f0eb8e70538d21b48d01a43ba1a21bb003007006bc500220d1e22130012bc0af21118dc1b0292bf0a92b925e2b525b2c103e46e24663601962602062112861f01d61503561103a10900aa26000cc72e000046d3be3bc3b63b410a05e0591a21f17172a420b0b48c41603b60183bb1e75692897253681b12615200175110f050f0480070063c100f21118d7d00ef9710e27c10fc7bf09d3bd02a3b907f3b515abc5002c1b0293bf18297f10862200d61503561304961103aa26000cc72e00008d357657246d2bd10705e0591e700c00306c0050a76e30b76c00801b20071b519153c02c7ec21699b3675930ce7410f11b725d20a0055340132071b37e41ab7232159931ac51d0115752a351505551302b1b91961bb00300700620f0eb21300158b0957cd06897d2147c50ca7c309421118d00924dbc5002c1b02920d0912090aa8e70538d01a463e07d63601962112861f01d617032615035a26000cc72e000072446d3be3bb2bd1b01070591e70a457a1387290929820ee2080057d50242071395251a11b20071b126152001751907051302b5110f050f0487d00ef7c91097c30947c10fc7bf09d10600b10502597f1081b51ce1b719357705220b05120f0ea8d307f1b91961bb0030070063b801800924dbc500220d1e23c100f2130012bc0af21118dc1b0292bf0a92b925e2b525b2c103e46e24662602062200d61b0a161503561304961103a10900aa26000cc72e000046d3be3bc3ba3b63b410a05e0591a21a16c71a21b40071b30806c10a700400c0031e30005255215185121ba1b81b61b00080061a136671c2a22080052072a171b3658ca3648c836320b05120f0ea3b80183c100f21300120d1e221118d000c1a56e56c3be3bc3ba3b63b405e0591e61e93bc0183b91e83b718d3b51e73bb1e63c100f000c1a3be21118d00b1070681050827cc0119a912051c2a05a10b672010774e1a805e0b021018210b01e7bd07c54a0c850d18300924dc1b029bc501664c01261f01d60f01010900aa26000cc72e000057246d3bf2bd1821389820ee57b10a7d50248d716352518205800905b26905f2573b91613bd1628c72128e51ae5150555330a57c50ca7e31aa10600b1051fe3bb0533b70723b515b8e60ed5341f710b01e7bd07c50d18321300105d00800924dbc5002c1b,
0x10005e85e45e25e05bf4173bf26721020e20c20a0b405f0f23700ae0150b12ab92821991d2aa57616556b2a97250377180500b3014c711100005cc5c141720b0b405f0a900520f10320d2a820b0ab2091b620713b74f0be05a00905906621300105d0082110b0000c1a5a058357305e06636f72121820e00520d0bf20b0712090ac20709673013c00058357321221005906600520f12420d0bf20b0712090ac20709671010b73013c0580092110b005f19d05b11f2be0af2bd20b5621ac5821e82c106621300105d008c1b004bc50163be0292b901b2b501a7bc01e10a0a960f010a26000cc72e000046d0290f257218297b0d61061fe2bc0af2bf0a93be0292b925e2b525b2c103e46e24661f01da26000cc72e000046d10a0a91f758310805a00905913805d008c1b02905f12000046d3be02926751d0115340137cd0bc7e405410400b1070d697a0f20091e05721077bd20bbc50027212182bc0af20e0052bf0a92b925e2b525b20d0bf20b0712090ac20709621118d21300110b1e87300442c1066c1b02958310863601961f01d10900aa26000cc72e000046d3be05f1201205a11089a808210400b10b1a21070c398a15f64c01262f02110900aa26000cc72e000058346d3be10820bbc50022bc0af2bf19d05e1a22b901b2b501a2c10665821e87bc01e60f010a26000cc72e000046d3be10b1a210220e0057161f120d0bf20b0712090ac20709673008f8df1e53bd1a23b51e705a00921118d3c100f21300105d008c1b02905913800058346d3be05e1a200520f10320b0ab20713b74f0be5a111f20d0912090aa72516457736e2110b005f19d2be0af2bd20b2b901b2b501a7fb0607d111c7bc01e10a1fe1070c321300198a15f2c1066c1b029bc50165821f764c01262f02162200d60f010a26000cc72e000046d3bf05b11f06910400b7fb08810b06b54b0346f818b0081831bb0031070cc50c07c64c01260f01010900aa26000cc72e0000bc47bd46d2bd20b01151c2677cd0bc00903497a0f254a0885340135721826f818b7fa0697e40542bc0af1bb00310400b2bf0a92b925e2b525b2c103ebc501646e24664c01263601961f01d10900aa26000cc72e000046d3bf10a1061fe26700903451d01154a0885340137cd0bc7fa0697e405410400b1070d697a0f25721823be1f76f818b1bb003bc50022bc0af2bf0a92b925e2b525b2c106610b1e864c01263601961f01d10900aa26000cc72e000058246d05b1f729f5662137141b220800520b0513b80183b72632071f720d0473bb0a272107e8cf0265730f297b0d696f11110600b1051fe3b51e705f04420f0313bd08c21118d3c100f21300173105a10b1e88df0bbc1b02961f01d61304910900aa26000cc72e000058246d3be05b1f70071b71931b51ce20b0513b80183bb0a28cf0265730f297b0bc7cc0111b318f1b11cc51c2671b91960090346f818b1bb00320d1e252402453c02c54a088534013bc50023b72632bc0af3b51e705f04420f0312bf0a92b925e2b525b3bd08c21118d3c100f73105a10b1e88df0bb2071f72c1066c1b0297d40c97ec15e7fa0697e405464c01263e07d63601962602061f01da26000cc72e000058246d3be10505b1fe0071b91961b11f600903450f04852402454a0887bf2a77d40c97fa06910400b10717e96c29e6f818b1b51ce1b71981b31391bb003007006bc50022bc0af2bf0a92b925e2b525b21118d20f03120d0915641b020b2a610b1e82c1066c1b02973109672506e7121b164c01262602061103a10900aa26000cc72e000058246d3be20705b1f72988ee13a74110c20800520b05120f0ea3b80183b51e73c100f2130012110b03b7263000c1a5933be3bc3ba20c20605e05b1e918350c07c00906bbc50022bc0af2bf36d2b901b2b501a2c10667dc0f87bc01e62f02160f010a26000cc72e000058246d10b1e820b3ba0183b92933b72920008df3c03be3bc3b41e518350c07c00906bbc50022bc0af2bf11f2b901b2b501a7fb0607bc01e10a1085a01298fc1e55820bb05a00905d0082c1066c1b0290591388de08c64c01260f010a26000cc72e000046d3be3bd05e1a22105791545761085730f297b0bc7cc0111b318f1b11cc51c2671b919600903452402453c,
0x15b803077c18476708425c02326511e26116926711d25f0da2630e378f0f477b0d00b40150af1120b10644111b846d02946e24626b0220b3014c7111064c01262406760f01010900aa26000cc72e00009359255e15d15cd5c852151d26811202326106a25d05c2650e825f0fe26707526304077a05778e02d77e07a7770b526b022c711100009255e15d15cd5c851d2680af1120232672b526106a2630c125d05c2650e825f0fe78722d77a05778e02d77e07a0ae0150b10455d908b98b0b97dc16752c1f00b51122691085a00884150ff54a0c851c2670091e05340135200175240247bd07c9251669340382bc0af4160f22b925e2b525b2c103e5d00e45cc0465f60c45e006fc1b00410b0a99820d57d40c997e0257d003f9a808299204a7e4054bc501646e24626b0220b3014c7111064c01263601962f02162602062200da26000cc72e00005835723bf2be1050880c800906b54b10dbc50022bc0af2b901b2b501a2c105f7fb0602bf02e7bc01e10a00b1050251070b197f04696a0815cd0d05b803077a0da7670c525e02325d12d40b22b2630e326511e2611694111b878f0f426713d46d02946e24626b022c7111064c01262200d60f01010900aa26000cc72e00009355e14142680b511237f7a519c0b4118c711100005f75a141726910817f40a0994150834131cb4111ca40f1c940d1c826818e46d029419098c71110000c1a4162be0f200520f10320d0bf20b0712090ac20709674f2b473013c0580092110b005f13e26802326511e26116925f0da25d12d78f0f42630e377b0d026713d0b40150b108805b0268fc2628ce04e4150ff54a0c80af19551c2670091e03c100f21300105d0085cc0465f60c45e006f53401340b22b7bd07cc1b0044110f397e0259a808299204a7e405493403810b0a9bc50169251669532b346e24626b0220b3014c7111064c01263601962200da26000cc72e00005a05835724173bf2bd10508818026802325f0610b50d02650e726106a25d09e78e04177a04c93d0399290274131bb40f1ba40d16858b0c057706391409f7381b972422c5620df26707526304021025777704305e0095c912305909097b0bc8df0cd7cc01152d16751c26750d1837dd0b93bd02a3b907f3bb0533b70723b515b0091e098a08b8d20a38e60ed21300105d0087bd07c5d80454111b840b22b5cc0465200175e006f534013c1b00410b0a993403897e0257d003f99204a7e4054bc500246e24626b022c7111063601962f02162200d61f01da26000cc72e00005a05834173bf2bd1050b105a08808854b03400818350c07c6f818b7fa0691bb00310400b1070cc64c01260f01010900aa26000cc72e0000bc47bd2bd10a07c18300906b50c07c2bc0af2c10a92b901b2b501abc50162bf02e7bc01e46d02960f010a26000cc72e00005833bf10b0a90071b722a1b52291b32286e82276f02266f42250080c853b22454322354722254b08579522179d2207a121f7a50dd0b00150af21e9251665730a941618e26602326918041311541111440f11340d11295324b5e337e5e537d5e937c5c01175bc18a5ba1897e737b7e937a7ed3797c41167c01877be1861b925926525325f24e26325225d1d226124f3671195a12645e10fb5e721d5ef21c5f321b5f70c75cd0c65d80d95cf0dc5d10fa5c80db5be1b75b80861b1147c1b0041bb00340b1cf7e50f97eb2b27f32b17f72b07fb0607d111c7dc0f87d31497d51882bf02e7cc1487c22af7bc01ebc50160b505f46d02926b0220b3014c7111064c0126482ae6442ad63e07d63c2ac63a37863837763601962f02162602062406762200d61f01d61703261503561304961103a60f010a26000cc72e00005833bf2c110b0a904f0ae0155b80860b10dd2c00af7a408576704b2bd07c54a0c850d1830091002100f220b0a92b901b2b501a20d04720f0312bf02e7bc01e72121a73115910a00b05e0661050251070e2c1b00497f046970132bc501646d02946e2460b3014c7111062200d61503560f01010900aa26000cc72e00005f65e85e45e25e05cc5c95c15bf5a05835734173bf2670b40a900520905b20707473837658b37593d3740b00150af37391b3725693717161dd213001c1b004bc50160b3014c71110,
0x1014c711100005d85cd2650b412000520b0712090ac20709600073121221020e20c11f0c800906b54b10dbc50022bc0af2b901b2b501a2c105f7fb0602bf02e7bc01e10a00b1051371070b198122f96a0815cf22e5b803077c18476708425c0232691bd25f0da2632be26511e26116977b0d078613f78f0f446d02946e24626b022c7111064c01262406760f01010900aa26000cc72e00005e15d85cd5772660b51140769250b541609977607541519b26602326918040b1cf4132bd2650e740f2bc26116c4112bb40d2ba0b50f42630c125f06125d05c92802f77a05794416d79609793c05d78e02d5cc0465e81565e006f97e02599a1a099204a46e24641909826b022c7111063e07d63601962200da26000cc72e00005c857351d1050af0a900c0031260050a76eb1506c00801b20071b51911b71161b126153c02c5200177ec2167d00ef99b15697f0465e90975cd1dc79716c26026625d04d76d38391a16b56812c7173829182b956619e7153819240765721077212a02102573b529d3bb0a28cf29c3b91618c72123b71608c51ad26520526711778722d0ae0150b50307671132691128bf2b83bd1620b10458df0cd8e51ae51d0115d908b52d1675c11a55150555330a55bf13251302b5110f050f0485b90817cd06898b0c37dd0b39731447c50ca7e31aa9710e27c30947c10fc7bf09d96b0b110600b10508805e11450d1831b91960091e07bd07c2bc0af2b925e2b525b2c103e10b0a99340384160f2213001c1b0041bb003007006bc501646e2460b3014c7111063e07d6350c262f02162200d61f01d61703261503561304961103a60f01010900aa26000cc72e00005833bf2be0880465cd05797e0ef77b0787d101752111b1b11f652411751d01151907051302b50f0480070067cd0687c91097c30947bf09d46e24662200d61f01d61b0a161503561103aa26000cc72e0000bc450c2bd2671070af00811726536109c3630bd35f09b6cf07b1b40071b30806c10a700400c0031e31bb0030070061b91961b7116000bc452552151c51851250c1b000811b0e49820ee5d107a7d502477f0d146e246626020a26000cc72e00005242bd2671070af11721787d11b00200c0051b589014636614553525d007006000bc452151c50c1b700811600c0051b500321789014687d11b53525d3661451b61a15241141b126152011572915d7251af20e0050ae01520d0bf20b0712090ac2070960b503073008f76711305a0092691120590908bf2b80b10458df0cd50d1831b919693403851d0115190705d908b52d16751302b5110f050f0485b90810091e04160f22110b021300105d0082bc0af7cd0687c910998b0c37dd0b37c30947c10fc7bf09d96b0b17bd0ccc1b0041bb0030070062b925e2b525b2c103e10600bbc501610b0a910508846e2460b3014c7111062f02161f01d61b0a161503561304961103a60f01010900aa26000cc72e00005833bf2be05e11402f9290275cc04657708e97e0ef8d30777d101746e24662200da26000cc72e00007245204173bf2bd1070af05b11510e5d00e492d0f59820ee57b16a7d50248d716346e246626020a26000cc72e00007285244173bf2bd1070af05b11402326704b26509a2630d82610b225f0c525d08426b022c7111000076750c2681133805692b78c51ad51302b76c2b62bc0af5bf1322bf0879710e27c30947bd0cc10600b1050829a90c42b925e2b525b2c103e5f710810b0a95a00be3be1f174e10371710220e00520d0bf20b0712090ac2070963b51e773008f2110b05621bc05a00905f13e76603021300105d0080590903bd08c0b411846e246c7111064c01261503560f01010900aa26000cc72e0000c1a8de8be5b858341726911206605f13e5a11080b41182681129240765720885c912397b0bc7cc01151c2675340135200170091e07bd07c9340382bc0af4160f22b925e2b525b2c103ec1b0045d00e45cc0465f60c45e006f10b0a9bc50169820d597e0257d003f9a808299204a7e405446e246c7111064c01263601962602062200d61f01da26000cc72e00005833bf2be1050880c800906b54b10dbc50022bc0af2b901b2b501a2c105f7fb0602bf02e7bc01e10a00b1051371070b198122f96a0815cf22e,
0x196a5b9023099419098c7111000041641441241040e40c40a0220af0002c02be2bc2ba2b82b62b42b201502326b022c7111000026826626426226025e25c00b00b10900acc72e000010a10610400a0150b3014c711100000b40b00ae0140052092ca2072c971f23605a00905913c73111f05f15f2112c120b38b5712357cb2c89782c75c623420f12a20d13477423326002325f06125d05c78e0410b00150af05d93d2bb4170389351b82632c641011840f15b26908326512041313840d1450b51145d908b5d00e457816e5cc04657601c5e006f98b0b99820d57d215c97e0257d003f99204a10400b1070b321300105d0087dc05910b02ec1b0042be088bc501646d02946e24626b0220b3014c7111063601962f02162602062406762200d61d23210900aa26000cc72e00005833bf2661182c072720d2060052090aa72506300057957721221020e20c20a05f15f38a26202325f1307960e59452bc26106a25d09e77a04c0b00150af02f9292755cc0465e815626908397e02599a1a046e24626b0220b3014c7111063e07d62200da26000cc72e000040f2662641050b415b0c800906b54b10dbc50022bc0af2c10862b901b2b501a7fb0602bf02e7bc01e10a00b10504a99306f5e10415b91d978f05c76708425c02326138993d2ba10711196e1f25bc2c50b00150af10e92d38891838726908325f2c42672c32652062632c291516846d02946e24626b0220b3014c7111064c01263601961304960f01010900aa26000cc72e00005d140d0b41452bd92802f0ae0150b104593410f0b3014c711100005d85cd4130b41380052090aa20712720b1a772506305e00905b08f8df0cd52d1be3b907f3b515a05913c8d20a373111f52015720f12a20d1342112c141409941703893504592804c0b00150af05777b06a26011840b1cf2690830b51145d908b5cc04657601c5e006f98b0b997e0257d003f99204a10400b1070b321300105d0087dc05910b02ec1b0042be088bc501646d02946e2464190980b3014c7111063601962f02162200d10900aa26000cc72e000058341241040e40c3bf2661180232630c125f06125d09e78e02d77a0570ae0150b11182690832651200b51145d908b5cc04657601c5e006f98b0b997e0257d003f99204a10400b1070b37dc05910b02e2be08846d02946e24626b0220b3014c7111063601962f02162200d10900aa26000cc72e000058341241040e40c3bf2662601180052111b92072c02090aa7390c072720d72506305e00905b19253410493c04120b13120d15578f06125e02326313820f1d025d1180590908df0cd52d1be41409941703840b1cf2690839350452651200b51145d908b57816e5cc04657601c5e006f58a01f98b0b97d215c97e0257d003f99204a7e405410400b1070b321300105d0087dc05910b02ec1b0042be088bc501646d02946e24641909826b022c7111063601962f02162406762200d10900aa26000cc72e000058341241040e40c3bf2662600b111800905f06305b07e72409172004720c1383b515b2113860590903b70728df0cd20f12b8e60ed52d1be41703853410493504593c0412692315730365d908b57a07957601c5e006f58a01f7cd0bc98b0b97d40c97d003f99204a7e405410400b1070b305d00897a1237dc05910b02ec1b0045c80432be088bc50f678f0c177604046d02946e24663601962f02162602062200d61f01d10900aa26000cc72e00005834153bf2662630b113838520a0052091977292bf20712705e00905b08f73111f21300105d008059090000c1a8de58357b3b63b421020e20c13808f05a00973111f05f25721138420f1d00590903bb0533b70723bd02a3b907f3b515a8df0cd8e60ed8d20a352d1be53410452015720d23041409941703893c04193504592804c0b00150af02d5d908b5cc0465e006f98b0b997e02599204a10400b1070b321300105d0087dc05910b02ec1b00440b1cf2690832be088bc501678f05c77b09e46d02946e2464190980b3014c7111063601962f02162200d10900aa26000cc72e000058341241040e40c3bf25d0b41180834140994171184131cb4111ca40f1c940d1c840b1cf419098c711100002690b408328e7862050b00150af05777b0e70b3,
0x153553252151c1b21b000802e02e46d0290002bf10b02903e46e246cc72e00002c110a03e25198b0c310600a10502597f25010b02e46d0290004692bf1ca1c699204a10400a1070d697a24c10b02e46d0290004672bf1c624a97e02510400a1070329721c510b02e46d0290004652bf1c52489820d510400a10704996e24710b02e46d0290004632bf1c924597e02510400a10703a96c24410b02e46d0290004612bf19b19bc711100004152670b411039dc711100004132671c839cc711100004112671be39bc7111000040f2671b82c3c7111000040d2671ad274c7111000040b2671ac39ac711100004132650b41ab399c711100004112651aa398c7111000040f2651a5206c7111000040d2651a22c6c711100004112630b41a12c2c7111000040d2630602c4c7111000040d25f0b401206064c012a26000cc72e00007fb10b00008264c012a26000cc72e00009a810508206964c012a26000cc72e00007fa1050692b06482aea26000cc72e00007f710b1a02b16442ada26000cc72e00007f310b19d397642396a26000cc72e00007f010519721663e07da26000cc72e000099a7ec10707d1a063e07da26000cc72e000099a10519215e63e07da26000cc72e00007ec10515e2b263c2aca26000cc72e00007eb10b0f90f9636019a26000cc72e00007e510b0191ab636019a26000cc72e00009927e410718804a636019a26000cc72e000099210504a054636019a26000cc72e00007e41050543956350c2a26000cc72e00009911070c21aa6350c2a26000cc72e00007e310715c2026350c2a26000cc72e00009917e3105149394631393a26000cc72e00007df1070f80f862f021a26000cc72e00007dc10b0210c362f021a26000cc72e000098b1070c30b362f021a26000cc72e00007dd1070b30b962f021a26000cc72e000098b7dd1050b9188626020a26000cc72e00007d510b0200ee626020a26000cc72e00009827d41070ee0d5626020a26000cc72e00009821050d50c9626020a26000cc72e00007d41050c9149624067a26000cc72e00007d310b067137624067a26000cc72e000098010513715c624067a26000cc72e00007d210511c11c62200da26000cc72e00007d110b00d0ef62200da26000cc72e000097e7d01070ef02562200da26000cc72e000097e10502503f62200da26000cc72e00007d010503f214621128a26000cc72e000097d1071281fc621128a26000cc72e000097d7cf10514814861f01da26000cc72e00007cc10b01d0d661f01da26000cc72e000097b1070d606861f01da26000cc72e00007cd1070680bc61f01da26000cc72e000097b7cd1050bc39261d232a26000cc72e000097910718e2c861d232a26000cc72e00009797cb10518a39161b0a1a26000cc72e00009771070a110961b0a1a26000cc72e00007c910710920461b0a1a26000cc72e00009777c91051893906192cba26000cc72e000097510718738f6192cba26000cc72e00009757c7105144144617032a26000cc72e00009731070320ca617032a26000cc72e00007c51070ca20a617032a26000cc72e00009737c51051862af615035a26000cc72e00007c210b0350e2615035a26000cc72e00009711070e2094615035a26000cc72e00007c3107094201615035a26000cc72e00009717c3105111111613049a26000cc72e000096f1070490fc613049a26000cc72e00007c11070fc38e613049a26000cc72e000096f7c110517e17e61103aa26000cc72e000096d10703a09d61103aa26000cc72e00007bf10709d2a761103aa26000cc72e000096d7bf10501e01e60f010a26000cc72e00007bc10b0100b160f010a26000cc72e000096b1070b10cc60f010a26000cc72e00007bd1070cc0c446e2460009a95f60c415646e24600099b5e815606f46e2460009935e006f20046e2460009905df18208b46e24600098a5d908b0e446e2460009835d00e422f46e2460009815ce18004646e24600097f5cc0461fb46e24600097c5cb17f12346e24600097a5c91232c746e2460009785c715b20346e2460009765c513238d46e2460009745c311f1a546e2460009725c10af13246e2460009705bf0991f246e24600096e5bd09838c46e24600096c5bb08108146e246000,
0x15f73bf2bf2671050b40bf12397b0bc5c80a97cc0365720268ce04e51c1161b60071b51915152cc76f3a11b318f1b11cc5240d153406577e07a78e02d0ae0140b10565c10af97318653c17291c0d37c408d8ee13a56a0627410f171805020a00520d0ad20905b2070747380bf2110b005f04420f03173105a05a0ac52007877a15a4160225d00e457a07957601c5920ae5e006f58a01f50d1831b91961bb0030070062130014151105830cd9820d57d40c97d003f7ec15e99204a7e405440f1b84111be4131c840d1ad40b1acbc5028c1b00e0003bf2bf2671050b40080bf0bc97a1237cc0365c80a95720268ce04e51c02e53314078d1705df18299114993a16f7e20ba5881067361732060052090aa7250bf1b318f1b11cc53c0d25240d179609777e07a0ae0140b111856808a7161dd20d1af2111b95340938e60a605a0ac2130014160225d00e457a07957601c5e815658a01f520078c1b00e4151109820d57d40c97d003f99a1927e405440f1b84111be4131c840d1ad40b1ac77a15abc501620f1bf20b2370007383bf2bf2671050b40080bf26536109c3630bd35f09b6cf07b1b40071b318f1b11cc1b725d53c0d25240d151d0a979609777e07a0ae0140b10645c912397b0bc7cc03692407653409357207e8e60a605a0ac4160225d00e457a07957601c5e815658a01f5200781b91961bb0030070064151109820d57d40c97d003f99a1927e405440f1b84111be4131c840d1ad40b1ac77a15abc50167390ad7200470003bf2bf26720d1050b40081af12397b0bc5c80a97cc0365720268ce04e51c02e53314078d1705df1829911491b318f1b11cc0ae01453c17253409393a16f7e20ba5241630b11188ee13a8e60a65881068d616a56808a74110c73905b7361337290927161dd20800520f03173105a2110b005a0ac05f06352007841602257a07957601c5920ae58a01f21300177a15a5830cd4151107d40c97d003f7ec15e7e405440f1b84111be4131c840d1ad40b1acbc5028c1b00e20b03720706e0007253bf2bf26720c1050b40080bf00520d0ad20909220b03720706e7380a87280a472406d05800905f0447310962110ac20f19f21300105d008c1b0043bd02abc50165830cd8d20a300058b57b5775213bf05a0ac0b0c1b00405f063bc501672422c0005775213bf2110ac0bf20c0052090ac20709620b07100073121221020e09619f05e00905906d7251af0005773bc20f05c05a19f00520f10220d0bf20b0712090ac20709671612c73004405e00905b19c57315a2110df56309f9150895b91c75691180b00140af0570590522c103e21300105d0084160227a408576704b5cc04657601c8d307710b029c1b00e41511054a0c850d18397e0257d003f5830cd52111d40f1b84111be4131c840d1ad40b1acbc502800077a3bf2bf2671050b400815a0012121ddc1b00420d04720f1af20b037bc501672107e72408e71708a0008d25775725683bf21005b19c12397b0bc5c80647cc0369240760005734172bf1050b115a0999711115be1717c204291a16b0005694172bf1050b11180cd4160224151102690830b50ed40f1b84111be4131c840d1ad40b1ac2661185f60c49a808210400a1070b37dc05910b029bc50162be0880005833bf0cd19c7a408554a0c80090f7000bc45f72670b50ed08554a0c87a519c0090f70b40140af0cd0b10455d908b5f60c498b0b99a808210400a1070b37dc05910b0292be088bc50162661189340380005834173bf2680cd12397b0bc5c80a97cc0365720268ce04e51c02e53314078d1705df18299114993a16f7e20ba5881067363a020e00520d0bf20b0712090ac20709673008f05a00905f2570590908df0cd2111f452d2b552239f3b515a3bb0533b70728e60ed78722d77c39e3bd02a3b907f1b318f1b11cc8d20a30090345240d152007853c0d254a14c53406577e07a77a0577960977a414b78e02d5d908b5d00e45ce18057816e5cc0465e81565f60c45e006f98b0b99820d59801377d211c97e02599a1929a808299204a10400a6f818b1070b321300105d0081bb0037dc05910b029c1b00e934038bc50162661182be0880005834173bf2680af0cd2586cf07b1b40071b71161bb00350d1831b9196000bc4,
0x11a24170d326400b40f1d191d0562611dc5c10af9731865200777c408d8d208e56e1a356a06272503771c20771805020a14540b1cf0b00146f818b0b511e0af1485d00e45ce1805cc04657601c5f60c45e006f1bb0030070062691c553323c25d04d2670bf9820d598013797e0257d003f9a808299204a26318525f0dabc50165830cd10b0294671c68e523b00092d77a76c7665884103bf2bf20c10610505b16918425c00b26511e26116977d22e26318525f0da77b0d078f0f40005e15d15cf5cd2682660b511e0f478e2315e006f58a01f99204a7e405410400a1070c398a08b5d813f10b0297871780b40830005822bf2691c50437760400b001426200b0b50d02650e700077b5cd5c826826626025e25c0ae1a11ec6cf3b26ca19000052151c1ba0091900df50d18300910005e0b0c1b004bc50160005623bf2110df3b126800b26325625f25525d2542651772611c276c2b676a3b076e1f526713d0005c05be5bc5664140b518a00c00306c0051746e30b76e01c11b202e1b117e007006000bc453553252151c00802e3af6e117400400c0030fd6cf1df0005325211b100800617e01e7be2cf96c0815ba3ae5643ad9163ac8c03ab50e18a00903454a1cd51117e53323a5341044140224111a14132cd51d04e8cf0265730367cd0bc97a1234172395c804393c04191f2d040f1d15200770b00145c311f5c10af8d208e0af02d9751449731865cc04657601c5e006f7c61767c408d97e0257d003f99204a6f818b5a00be56c14156a06210400a1bb00374e0ab72503771a17571805040b1cf10715abc50165830cd40d06078f0c177604010b029c1b00e00093a3bf2bf26320b0b405b01e1ff7c117e5663aa96e0985bc2c58c23a99183a810400a10715a10b0295830cd0005114153bf2bf0b105b17e00c00306c0051746e30b76e01c11b202e1b1261007006000bc453553252151c51050e00818a1af25f06125d05c78e02d0005e15d15cd2682660af14806125e1af78e02d0ae0140b119b5c715b97918a5cb17f97d1487ca2357ce1fd5702365743a771e2c925d1d65df1825bb08199114996d01e7e20ba7be2cf5881065641b07361737221b37121b12060052091455bf0999711117c204256808a7161dd5cc0465e006f2110b02670bf97e02599204a05f04420f03110400a21300173105a10715a5830cd10b029c1b00e2690830003bf2bf20c20a0b405b14523326000b2632ce7793a677523426510525f12f78d0b876d0580005de5ca5c65be26826625c0b119b1f391d0565c10af9731867c408d56a2388c63a55141911b40071b11cc1b318f1b725d1b919600903454a1cd41402240f3a451d04e8cf0265730367cd0bc97a1235c80434111a177604026200b2612332651054132cd7752349211a678d0b893b1c00b00140af1af25d3a341719b25f1db5863a25bd09896f17e7c01ff56621340d1457342855c715b97918a7ca23557023671e2ca5c51329771897c820956e1a371c2a252416353c1725340938d616a8ee13a8e60a65df1825d00e457a0795cc0465920ae5e006f58a01f9911496f818b2670bf9820d57d40c997e0257ec15e99204a7e40547e20ba1bb00300700610400a5a00be58810640b1cf26908310715abc50165830cd10b029c1b00e74e1b674110c73905b7361337290927141b20005693bf2bf2090b405b14500b2650e726106a2630c177a05778e02d0005e15cd26826625e25c0af1af00b2650e726106a2630c125d05c77a05778e02d5cc0465e006f0ae01426908397e02599204a0b11180005895875694172bf26625e1050b419b0bf0b50ed5f60c49a8082bc50280003bf2bf2671050bf1dd20d04720b0502110b072107e71906271708a21300105f04420f03157303656b08d569042c1b00e73105a7cd0687c50ca7c30940005822bf10705b15a10220e09671612c21110073004405e0090590528d30775210ac05b1de1070b196a0235691185b80e00b00140af14b7a514c76619454b03450c0de0080bf4651c54691ca4631c946119b6f818b6bb1da41602257a0795ce18057601c58a01f21300105d0081bb0034151107d40c99801377d003f9a80827e405440f1b84111be4131c840d1ad40b1ac4671c6c1b00ebc50165830cd000,
0x104a000bc42681050b50ed1e44140224131ab40d1a226400b2670bf40b1cf0b51f54671c64110f392506425f1312631eb5c912325d1c42611ee4170d340f0cb97b0bc7711c376f14a91d0567cc0365c311f5c10af5720269751449731868ce0a27c61767c408d3ba01856c14156a0623b90513b70b471a17571805020a1f13bd08c3bf01e8df0bb71708a10715a05a0093b51e705916905f11d2111183c100f21300105d00857601c5961795a00a058a01f2691c5c1b0047d003f7f01977fa0697e4054000bc45825682bf1050b117d1a854a0c8bc501674f0b60091003be18d05e0b0000c1a5a12111180af5c005697318691c0d37c408d56a06271805020a1f171708a5691183bd08c8df0bb05a0093b51e705f11d05916921118d3bf0bf21300105d00841602257601c59617958a01fc1b00e7d003f7f01977e405440f1b84111be4131c840d1ad40b1ac4151100005822bf2671050b40b10bf0df3be18d21017457601c58a01f5690425630877d00ef7e418805b15a7c30947bd0cc10600a10502599306f97f0465e102d5cd05710b029c1b00e78f05c77b09e0005822bf25d0af17400905916905f10221300105d008000c1a58b58257756821005a17405a5830cd05a19f7300313be01820e0053b51e73c100f05d0083bd02a3b907f20b03705f0c020d0ad20905b2070743bb0533b7072c1b1428d205272406d7380a88e609500058b57721221005916900b2630c126116c2650e878e02d79609777e07a0ae0140b119b0005e95e15de5d15ca5c65be26826625e25c0b412c10271612c20e09673004400058256821221005f10206f5e104199218893d0397e501f58b09578f0658e709353502e5200778d205205800905f04473109620f19f3bd1628e51ae0090de51d07553314050d19477704378d0b87670e05c91235df1825b90236bb1da97b0d69910c296b0b11bb00310600a21300105d0085830cdbc50281050bf05b01e10b029c1b00e0005774173bf2bf2672100b11453b67453b520e09673004400059758221221005f11d02e51d0115330a50091e07cd0687e315c7bd0cc534013000bc47e55212bd1070e711d77b3b492821941602241511040f1b84111be4131c840d1ad40b1ac0005cc5775212670b40af0da1c16e11741b20071b523e6e323d0005345321ba1b81b61b00050ac0071b31c11b523e6e11746e323d00400c0030fd53502e1b117e53323c8e523b5890ba7e31499901825de1c093a01e26200b2650e71b711650d1831b919600919051d04e8cf0265730367cd0bc97a1235c81a177a0ac25f13125d1c44170d37711c391d0562611dc5c311f5c10af97514497318653c1725200777c61767c408d8ee13a8d208e56c14156a0627410f172503771a17571805020a14520d0da0b00140b511e0af1485d00e45ce1805cc0465920ae5e006f2670bf9820d598013797e0257ec15e99204a10400a1bb0030070062691c510715abc50165830cd10b029c1b00e0005773bf2bf05b01e0fd6cf07b1b40071b31506ea12600053d5211ba1b81b61b00030fd23b8e423c5890ba53202e0091907e314952015751d0ff9901824140225de0b84131ab40f1a540d1a278c10592804c26400b77b1a126113425f15525d2304170764110f326304092506477704353409340b1cf0b00148e60a60b511e0af1485d00e45ce1805cc0465e006f58a01f5c91232670bf9820d598013797e02599204a7e405497b0bc10400a7cc0362691c510715a1bb00357207e5830cdbc501610b029c1b00e7390ad7200470003bf2bf20d05b0da0c854b1a800910021009620f1bf74f0b67390c073004405e0090590528d30775210ac05b1695890ba7e31491070c399018298a08b5de0b892c0e65d81204111aa78c10577f0e876d17776709a26400b26318525f0da0b00140b511e0af1485d00e457a0795ce1805cc04657601c5a00a05e006f58a01f2691c521300105d0082670bf9820d57d40c998013797e0257d003f7fa06999204a7e40545830cdbc5016c1b00e00077a3bf2bf26025c20c1050ac0bc7cc03697a1235720265c80648ce04e9240ff51c11b51928f5133b39211a65c513297718991b1715bf1ef1b117e50d18300903454a17d7c82095241254140224131ab40d,
0x11adbc502841511026619b40b1cf4110f341310f40f0cb25d04d0b503092506493b1c093504591d05676d0587670e03b51e70580095c91235df1825c715b5cb17f5c51325d908b5c311f5c10af5bf0995690425b902305f04405b15a97b0d69910c297918e97d1289770a198b0c39751879730329710e27c309496b0b17161dd73109610600a21300105d0082691c510501610b029c1b00e0005823be2bf21020e20c20a0b101e0071b318f1b11f653c0d25240d17960e577e0e65e81565d00e499a07d9820ee9450d47ed0ae92d0f57d50795930ce57b0a474110c7290922080052071b37232151b91960090de5753b76bb1da50d1949271fa8d01a453406578e04193d0391bb0030070064160225e006f50f2d340d1adbc502841511099218826619b40b1cf7e501f4110f341310f40f0cb25d04d0b503058b09592506493504591d05676d0587691ed7670e00580095c91235df1825c715b5cb17f5d908b5c10af5bf0995bb0815b902305f04405b15a97b0d69910c297918e97d12898b0c39730329710e296d03a96b0b173109610600a21300105d0081050162691c510b029c1b00e8e70530005823bb2bf21020e20c20a1b61b40b101e0183b70723b907f8e60a68d208e73907472506e2061e93bb0a28cf0265730367cd0bc97a1235c804377604026200b2650ba26108d20d1367161f120b18425f12f25d04d76d0580b00140b511e3bd08c20f0318df0bb73105a05a0093b51e705f11d5bf0999711113bf0165ce1805961790591692111187c204256817d0af148267028bc401e9801377f01973c100f21300105d0085d00e45cc04657601c5920ae5a00a05e006f58a01fc1b00e2691c59820d597e0257d003f7ec15e7fa06999204a7e40540005822bf1050160183b70723b907f8e60a68d208e73907472506e2061e93bb0a28cf0265730367cd0bc97a1235c804377604026200b2670bf25f12f25d04d26108d2650ba76d0580b00140af1851b71931b51ce20d1367161f120b1843bf01e3bd08c20f0318df0bb73105a3b51e705a0090591695bf09905f11d21111897111157601c5920ae5961795a00a058a01f0b50ed7c20423c100f21300105d0087d003f7ec15e7f01977fa0697e40542691c556817dc1b004000bc45822bf10501e0052091332071737371065890ba7e31492111189901825a00a02130015de0b87fa069c1b00e78c1050002bf26520e20c20a1050b105b0ba0183bb0533bd0cf8e60a68d616a73905b7290922080053b72632072a171b14156d1767c71443b91618c723856b08d97411f5c21c33b51e705f15f7c51869720af5c014a76e1ee3bf01e21111857a07957816e57601c5a00a058a01f3c100f2130017d40c97d211c7d003f7fa0697e4054c1b00e7702d20002bf26120e20c20a1050b105b08d0071b318f1b11cc1b91960090345240d154a14c53c0d253406577e07a7960977a414b26614878e02d6f818b5d00e45cc0465e81565f60c45e006f1bb0039820d597e02599a1929a808299204a000bc42681b61b41050af1852b77172958c52d13ba0183c100f3b90513b70b4000c1a5693be3bc3b420b05e05b1842653630bd36109c35f09b6cf07b1b40071b318f1b11cc0091905200785240d153c0d253406551d0a977e07a77a05779609778e02d2661480ae0140b117d1b70e91b92080b50ed1bb003bc51845c912397b0bc7cc0365720268ce0a23ba0183b90513b70b420a1f13bd08c3bf01e8df0bb71708a05a0093b51e705916905f11d2111183c100f21300105d0085d00e45cc0465e81565e006f2691c557601c5961795a00a058a01fc1b00e9820d597e0257d003f99a1927f01977fa06999204a7e40540005825682bf10517d0224131ab40d1a226400b25d1c47711c32611dc40f1d15c311f5c10af97514497318625f1317c61767c408d4170764110f326304056c14156a06292506477704340b1cf05a0090b00140b511e0590ce0af1485c91235d00e45ce1805cc0465920ae5e006f05d00897b0bc9820d598013797e0257ec15e99204ac1b00e7410f171a1757180507cc0364150f6267028000bc57165733b62bf26820b10505e1840ed26611e5d00e45ce1805cc0465f60c45e006f9820d598013797e0259a8082992,
0x14170a925d17410b02940b1cf2690830005cd5822bf0b40af0120f39250b577604026200b25f0df2671be41002240d01240f1d14150607380a805800905f1024131382651202611dc2110575c91235d908b5c10af56904256308797b0d605b15a98b0c39730327c30947bd0cc10600a21300105d00810501640b1cf2690834170a925d17410b029c1b00e0005cd58b5822bf0b40af0120605350d151d0ff5201575240de9250b577604026200b25f0df8e60957380a805800905f1022651202611dc2110575c91235d908b5c10af56904256308797b0d605b15a98b0c39730327c30947bd0cc10600a21300105d0081050162690834170a925d17410b029c1b00e92802f2671100005cd58b5824152bf0b40af06013120a00520f19a21300120905b20707420d155000c1a73941626825f2100df12b20e00520b0f17400ce5920ae7ec07d99b1565e916d94528c26200b25f28b53d0d105800905f10278d17021105793a23a5df18256904256308753202e9910c205b15a7c30947bd0cc00919010600a21300105d0081bb0032691c51050164170a925d17410b029c1b00ebc50f620d0ad20905b20707400073958253552552151c4152bf2662642600af0d100520b05120d1e23b80183bf1632072113bd0cf20f15d2090928d610a7280a457a0797d40ee9830e45d110e92d1250580093b51e705f10221105756904256308705b15a7c30947bd0cc10600a3c100f21300105d0081050163bb0533b707210b029c1b00e0008e75825244152bf0af0de2653630bd36109c35f09b6cf07b1b40071b318f1b91961b11cc1b725d0091901bb003007006000bc453d53552552151c0d127c36005e35f2681b20071b129087b3ba6cd1f83671463633b91b523e36520f51f1f98911b56e323d87920e9273b800400c0031e37782ce52412592c10e5d00e49820ee7d507957b10a8d70cf3bc0181b70e93b90511b919620a00500919020d0ad20905b20707451d0ff7380a80580093b51e79250b558a01f05f0445cb17f5c91237e418873109697d12897b0d605b15a99306f20f12b10600a3690331bb0030070063c100f21300105d00821118d5e105d2691c51050167760404170a9bc50f610b029c1b00e3bb0533b70723bf09393d1040008e75825345214152bf2630af06001225e00b2630602671ad00040d26826426025c0b401204697e0ef5cd02f7d101c92902757716958a0a905800905f10221105756904256308705b15a7c30947bd0cc10600a21300105d00810501610b029c1b00e0005824172bf0af0a906f9921885e105d7e501f93d03900058a4172bf1070af0a90df3be18d000c1a5622110572653630bd36109c35f09b6cf07b1b41851b725d51d0a95c912397b0bc7cc0365721541b91961b318f1b11cc0090346f818b1bb00300700652007853c0d25240d154a14cbc502853406526614877a05777e07a7960977a414b78e02d2690830ae0140b50bf5d908b5d00e457816e5cc04657601c5e81565a00a05f60c45e006f98b0b99820d57d211c97e0257d003f99a1927fa0699a808299204a10400a1070b310b029c1b00e3bf0cd7dc0590005832bf0b00340152bd10d2bb03d2b901b2b703c2b501a2b303b2c105f7fb0002bf0297bc01010a00a1070b196a0235b803076711350d18354a0c81050ed0090f7bc50282691bd26611477b0d00005f75e15d85cd5770b50bf02e00919052007877a04c5340655cc04678e04197e0ef5e006f7d101c9290279921885770527e501f93d0398d302a58b0a83bc1f17390ad71713620c01e1bb00341602253314051d07540d1adbc502841511026619b40b1cf4110f341310f40f0cb25d04d20f0ba0580093b51e70b503092506477704378d0b893504591d05676d05805f1027670e05c91235df1825c715b5cb17f5d908b5c10af5bf0995690425b902305b15a97b0d69910c297918e97d12898b0c39730329710e27c309496b0b110600a21300105d0082691c510501610b029c1b00e0005823be2bf21020a0b101e0183c100f3bd1353bb0eb3b90ea3b71223b5158000c1a3be21020f20a05e0ba0052091332071737372d58e41623bc1e63b71603bb01e8c52a456d23991f2d056f2d49211a658916f1b71931b51ce41602240d,
0x10542bf00e00097b96b5d910501201c57708e8d302a3bc1e58de08f05a00905f0c058a01f3bf0cd7d003f7e405410400a1070b37dc05905913c10b0295820163b50ec3c100f05d008c1b14221317a74e0ab73823773107172503720a00e0002bf00e1eb26200b25f15525d23071713620c00520909272816a2651202690830b511457a0794170389350455d908b98b0b926102220706e72408e3b72d68d70cf8d302a3bc1e58de08f05a0097310960591693b51e720f0ba2110b03c100f21300105d008c1b00e0b001226701e05f02e5cc04657601c5e006f58a01f7d40c997e0257d003f99204a7e405410400a1070b33bf0cd7dc05910b0295820160002bf20a00e1d75a10b656619e74e13b71523f20600520d0912090aa72506357601c7d003f10400a20f0311070b321118d2130017311593bf0cd7dc059c1b00e10b0295820160002bf20a05f02e0052091b620713b74f0b605e00905b08d5a00a020f12a7fa06920d1344170389350452691bd0591695d908b57601c58a01f98b0b97d003f7e405410400a21118d1070b33bf0cd7dc05921300105d00810b0295820160b0012c1b00e77b06a0002bf26120a0221104140220b50bf40f1b84111be40d1ad40b1ac4170389350455d908b5cc04657601c5f60c45e006f98b0b997e0257d003f9a808299204a10400a1070b37dc05910b0295820160b00124131c80002bf26701e0806c10a71b200700400c1b51910091900030fd1b126153c0d27960e55e815699a07d7ed0ae1b92085152cc5113bb50f2d352007877a04c5cc04697e0ef9450d47d101c9290275930ce57706d1b70e97410f172503720a01e51329176f14a76b2777691ed4160224151100b50307670e005800905f10256904205b15a21118d3bf02e1bb00300700651d0754111be40d1ad40b1acbc502826619b2691c541310f40f0cb25d04d77704393504591d05676d0585cb17f5c91235df1825c715b5d908b5c10af5bf0995bd0985bb0815b902397d12897b0d69910c297918e98b0c39730329710e27c309496f04996d03a96b0b110600a10501621300105d00810b0290b0012c1b00e0005822bf01606f9921885e10417e501f93d03958b0958e709378f06553502e53314000919052007877a04c5cc04697e0ef7d101c92902757714578d0b805800905f10221105756309f4160221bb0034151104111be40d1ad40b1acbc502851d07526619b41310f40f0cb25d04d0b503077704393504591d05676d0589150897670e05cb17f5c91235df1825c715b5d908b5c10af5bf0995690425b902397d12897b0d69910c297918e05b15a98b0c39730329710e27c309496b0b110600a21300105d0082691c510501610b0290b0012c1b00e0005823bf2bf02e0f7008183bc502826600b50c11326509a2630d82610b225f0c525d0847660305b902396b0b110600a2691c51050165830340b401210b0290002bf0b001202241511040f1b84111be4131c840d1ad26600b2610602630c125f06178e02d5e006f99218820f19f7e501f20b03720706e3bd02a58b16972406d8d205205800905f1022110575630877bd0cc4170a926503657601c7d00ef97f0465cd01225d17440b1cf56904205b15a7c309410600a10501621300105d00810b029583034c1b00e0ae0142690830002bf0b40b00120ce74110c05800920800505f1022110575920ae5690425630877ec07d05b15a7c30947bd0cc99b15620d13410600a21300105d0085e90972691c51050164170a910b029c1b00e79716c0005822bf26120e20a2060af06019000802e1bb003bc50f653323a93b17053410451d04e8cf1a95730365200773be1e272004720c0052090927280a457a0797d40ee9830e45d107a4140224131ab4111aa40f1a540d1a278c10593c05d5e006f9921883b726320f19f7e501f20b03720706e3bd02a58b16972406d8d20520580093b51e705f1022110575df18256904256308757601c7cd0689910c205b15a7c30947bd0cc7d00ef10600a21300105d00897f0461050164170a910b029c1b00e5cd01240b1cf77f0e80005822bf2650b40af03602241511040f1b84111be40d1ad2661af25f06178e02d5e006f9921887e501f58b0124131385d908b98b0c310600a105016,
0x10ab7250372bf00e00057721020b0580120765720269250648ce04e5c91233be0e997b0bc1b60077cc0111b318f1b11cc1b519151c26751505552402453c02c5340137c51867d40c97ec15e7e405410400a1070329720af5c00560b001c1b919691c0d30091e04160f27bd07cc1b0041bb00300700656a06271805010b016bc50022bf00e0008d33b82bd21020b05b01c15699a07d5e912c7ed02c5d00e453d0fd9820ee00200c7d50245e006f0050ac52511b9921885350731b117e7e50e75200177d00ef97f0465cd12026400b25f28a2612d225d1c47733c27713c15c51325c311f2630407770b59240765720268ce0a22671170ae0142690830b518a56717b8c33c09202d491e2399770a19751873ba0181b70e93bf01e56e1a356c14171c20771a1754152dc5330a55cb17f5c912351d0115df1825c715b5190705d908b5c10af5150555bf09951302b5bd0987e315c97d12897b0d67cd0689910c297918e7c910998b0c39730327c50ca9710e27c309496f04910600a10501c1b919650d18391c0d32110b00091e03b50ec3b70b44160f23c100f05f0b67bd07cc1b0041bb0030070063bd02a5a00be56a06274e0ab71805071524110b016bc50022bf00e0008d33b82bd20b0b005b01c12c25d05c25f13078e02d7960972671170ae0142690830b518a56717b8c33bf5e815699a07d7ed02c5d00e453d0fd9820ee00200c7d50240050ac52511b1b71161b117e1b919650d1835e006f0091e09921885350735330a55cb17f51d0115df1825c715b5190705c10af5bf09951302b5bd0985110f07bd07c1bb0030070067e50e77e315c97d1287cd0689910c297918e7c91099730329710e27c309496f0497c10fc10b016bc50025200770008d37144143bf2bd1070b005b01e0183bf04e3bb0a28cf0265730769250b57760755c912326614897b0bc0ae0147cc0110b50ed51c2672691080091e03b70b43b50ec4160f23c100f7bd07cc1b0045a00be5d00e45cc0465f60c45e006f53401310b016bc500274e0ab9820d597e0259a808299204a7e40542bf00e0003bc3b82bd20b1050b005b01c0ed26913e0b4014bc50020af05d2bc01f5e006f10b01999204a7e405410401c0b10129162db5643be91d2aa9182b98df1e53bd0cf8d63bd8bf3bc93d03958b0c07382373bf0889340385820447310719240765721077212947132a656b2a956619e3b81a740b15191409f3b50ec4160f23c100fc1b14221317a5620e174e0ab7180507152417111012bf00e00092920b05f0120152c10db2bb03d2b901b2b703c2b501a2b303b7cc01d7bc01010a01f2bd01e5c912397b01c2bf00e000c1a93c92591c9199178de8be58356340a1040b001c25f2ba0152b925e2b725c2b525b2b325a2c103e2bf00e0002bc10a01f2662651202611dc25d1d65cc04697e0ef7d10175210e77e418899306f5e105d2671170ae0140b503076711326911250d1835d908b5c10af5bb0815b90230091e098b0c397303296d03a96b0b17bd07c4160f210600a10b016bc50022bf00e000c1a93c9259199178de8be58356340a2bd1040b001e01600906b7bc0100002bd10b01601600906b2bc0152c101c2bb03d2b901b2b703c2b501a2b303b7bc01010a00a1070d62bf00e00097b91c1040b001c07b6ce1d85210da57616572503720a1ce1b40071b711a1b30806cb1816c12da1b925920d04720f0310081831b11473671191bb00321118d72121a7311595122d951c1d5bc50283bf08805e06657216626600b58224050c1135a12644160f226525325f24e9342d826124f76c2d776604f26325225d1d2c1b2497761d492421e5e10fb5f70c75cd0c65d80d95cf0dc5d10fa5c80db5be1b75b80860ae0142690837e50197fb0007d100d7dc0217d30677d50207cc01d7c20357bc0100b505f2bf00e00091c2c110b0b001c10d7fb00054a0c810a07cbc50020007bd2bd0080160c854b10d00906bbc50022bc0152c10c62bb03d2b901b2b703c2b501a2b303b7fb0007d100d7bc01010a00a1050125cc2ab1070d696a02397a1235b80895d80455c80642bf00e0009359299259150b10121e00082677bd07c53401351d011bc50022bc0152bb25f2b925e2b725c2b525b2b325a2c103e10b0197cd0bc7e4,
0x11ce7d40c97ec15e7e405410b016bc50020003be2bd21020e20c20a1050221353bc1e920e1932071981b60071b51915150557c51863bb1b45920d49440e57971303bf04e05f10725e1a18cf02672107e26707557307677704392506426106a25d09e5c912377a04c97b0bc0b00140b50ed7cc0111b318f1b11cc0af02f26910851c2675240245cc04653c02c5e81565f60c45340137d40c997e0257ec15e99a1929a80827e405410400a1070329720af5c001e8d314320d0917251645a01298fc26254a0c81b91969290270091e04160f23c100f7bd07cc1b0041bb00300700610b016bc50022bf00e0005762bd21020a05b01e00b26917826704b25d0842630e325f15226512e26115378613f7660300b40140b117191a16b56808a7161dd41310f5d908b5bf0995b90230af11598b0c39710e296b0b110600a10503f7d10175210a340f0cb4112de40d2dd20f03173105a9352405830883be01e91d02250d1839290270091e04160f221300120d0917bd07cc1b0048d314372516410b016bc50022bf00e0005c05762bd21020a05b01e1cc52402453c02c5340137d40c97ec15e7e405410400a10701e9162db56717b5641b08c324271523f7121b13bc0183b91611b00071b31391b71931b51ce20600520f0ba8c72383b72d63b51e705f16556b0d31b91969290270091e04160f23c100f2130013bb1b420d0912090aa7bd07cc1b0041bb0038d314372516491d02210b016bc50022bf00e0005c05763be2bd21020a05b01e07826619b77a04c25d1d60b00142690830b518a4153c60af02f5cc04697e0ef7d101752101e5cb17f5df1825c715b5bf0995bd0985bb08150f04897d1289910c297918e9710e296f04996d03a7bf09d0009289178d25c05662bd21020c20a20810705e01e2428c217b3bc1e571523f8de08f20600573109656618a20f0ba41517c3bf08891409f5821785621bc26800b26704b2610b22630e325f15226512e25d12d78613f7660300b40140af02f5cc04697e0ef7d10175d908b5bf0995bd0985b902352101e98b0c39710e296f04996b0b110600a1050220b10564133c540b3c45a01298fc2624112de40d2dd54a0c850d1839290270091e03b51e74160f23c100f2130017bd07cc1b00405f16520d0912090aa8d314310b016bc50027251642bf00e00091d5c05762bd21020a05b0220071b31391b117e1b91961b71931b51ce2060050091e020f0ba2130017bd07cc1b0041bb0030070065330a510b016bc50027e315c3bf0a30008d25212bd21020c20a20810705e01e15699a07d5e912c7ed02c25f06125d05c53d0fd78e02d00200c5d00e45e006f0050ac9820ee9921885350737d50247e50e71b711652511b1b117e5200177d00ef97f0462671175cd02f0ae0142690830b50294152dc5330a55cb17f51d0115df1825c715b5190705150555bf09951302b5bd0985110f05b90237e315c97d1287cd0689910c297918e7c91097c50ca9710e27c309496f0497c10fc96b0b110600a1050220b10565c10af97301e91c0d356a0621b919650d1830091e07bd07c1bb00300700610b016bc50022bc01c5a00be9290274160f2c1b1428d314305a00905d3c321317a05f16557701271805074e0ab7250372bf00e00021020b05801224171417b8c32423bc0183bf08858217878613f5d908b98b0c310600a3bb1b41050828d31439a90c457701210b0165f710805910b2110b03b90513b70b43b50ec2bc01c4160f23c100f5621bcc1b14226800b21317a26509a2630d82610b225f0c525d0845a00be74e0ab71110156618a26713d7660302bf00e0005c05be5bc5b851041420b0b505e05b0290140b50ed0af02f2691085cc0465f60c497e0259a8082000bc49285a14171050b00220071b70e91b318f1b11cc3bf0a31b51911b919651505552402452001753c02c5340130091e07c51867d40c97d003f7ec15e7e40547bd07c1bb00300700610400a10b016bc50021070320009738d22bd21020b01e2642c00152bb03d2b901b2b703c2b501a2b303b7bc01010a01f2bf00e000c1a5a12bc01c0152bb03d2b901b2b703c2b501a2b303b2c12647bc01010a01f2bd01c8d208e5a00be05a0093b905105f0129282194160f205d008c1b14221317a74e,
0x158204471114e50d1837310962080050091e04160f22130017bd07cc1b00410b016bc50022bf00e0002bd21020e20c20a20605f02200520f10320713b74f0b620d0912090aa72506305e02d57601e5a01298fc26254a0c80091e03c100f2130017bd07cc1b00410b016bc50020002bd21020a05b01e19b26706525d05c78e0410b00140af05d93d03958b0a673903e20f03173105a8e70933be02d5e006f58303899218893503a7e50135350345cb17f5df1825c715b5bf09997d1289910c297918e9710e210600a10502e2690830b50364160f2213001c1b00410b016bc50022bf00e0002bd21020a05e05b02d00520d0ad20905b20707400073921221020e20a03e1e95920d494416d5e81563bb05399a07d8e60a67ed02c73905b53d12620800500200c2071396eb1500050ac1b20071b117e5200177d00ef97f0465cd1af25f06125d05c78e02d58a03993c05d2671170ae0140b117191a16b56808a1b51ce1b719320d1367161f13bd08c8df0bb20f03173105a5e006f5330a55bf0991b919650d1835830389921887e315c9710e20091e03b51e74160f221300193503a7e501310600a2690837bd07cc1b0041bb00300700653503410502e0b503610b016bc50022bf00e0003be2bd21020a05e05b02d12c5e815699a07d7ed02c53d0fd5d00e49820ee00200c7d50240050ac52511b1b117e1b71165200177d00ef97f0465cd1af25f06125d05c26711778e02d0ae0140b10455d908b98b0c31b919650d1830091e05e006f5330a55cb17f51d0115df1825c715b5190705bf09951302b7bd07c1bb0030070069921887e315c97d1287cd0689910c297918e7c91099710e27c309426908310b016bc50027e50130009355342bd1070b403a29a3bc1e58de08f8e73c873109620f1bf7393c73bf08858217858b23178613f78f0f426800b26704b26509a2630d82610b225f0c525d0847660305d908b5b90235e006f50d18398b0c396b0b19921880091e03b51e73c100f21300110600a7e50137bd07cc1b00410502e53503410b016bc50022bf00e0002bd21020a0b505e05b0361bd77b0d026800b26704b26509a2630d82610b225f0c525d0847660300b40345cc04697e0ef7d10175b902350d1835210e796b0b10091e010600a7bd07c57601e10502e10b016bc50027e40730005352bd21020a05e05b0340b577604026200b25f1307960975e815699a07d7ed02c53d1911b40071b303425d1d62671170ae0140b10645110f05bb0819240762651202611dc5c912397b0d67c10fc96d03a57203e1b10365cc04697e0ef1b725d7d101751d0115d908b5c10af51505550f0481b919650d1835210e77cd06898b0c39730327c50ca7bf09d0091e04160f210600a7bd07cc1b0041bb0030070067e407310502e10b016bc50022690832bf00e0005352bd21020a0b405e05b03413a8ef17274110c20800520706e7241155920d494416d0ae0140b117191a16b56819c20f03173105a8d30775830883be03e20d04772107e5e815699a07d7ed02c53d1911b40071b725d1b30341b10361b919651d0115150555bf0995110f050f0480091e04160f22130015210e77cd0687c50ca9710e27c10fc7bf09d7bd07cc1b0041bb00300700610600a10b016bc500257601e10502e7e40732bf00e0005725352bd21020a0b405e05b03e0183c100f3bd1353bb0eb3b90ea3b71223b5158c1b00420e1ce000bc43be21020c20a1b505e03e1e000800c7bd07c00700600306c00512110b016bc50026e31996bc0d700053550e2bd1b103618f52402453c02c7d40c97ec15e10400a1070947c202b5120a700400c0091e07bd07c00700600306c10b016bc50026e30b76c00800005355102bd1b30340183bd1353bb0eb3b90ea3b712220e0223bf04e20d0478cf02672107e5730290b50ed5c912326910897b0bc5a01297cc0118fc26251c26754a0c80091e03b51e74160f23c100f5f60c45340137bd07cc1b0049a80827e405410b016bc50022bf00e0002bd21020a10505e05b02e0752661487770b50ae0145d00e45cc0465e006f0b10649820d597e02599204a2690839240760005c857351d4171050b40290071b91961b318f1b11cc0091e052402453c02c5340131b71937bd07c1bb0031b5,
0x112397b0bc7cc01151c2675cc0465e006f53401397e02599204a7e405410400a1070b37dc1672690830b502d52c3d441517c4131bb41124340f1ba40d16840b15173004458308891409f05e0b03be18d56205750d1830091e04160f27bd07cc1b00410b016bc50022bc0122bf00e0002110120dd0b00140af04f7a408576704b54a0c850d183009100bc502826600b05e0b026908325f24e26124fc1b24925d1d22632522652535e10fb5d10fa5cf0dc5cd0c65f70c70b505f5b80862c00152bb03d2b901b2b703c2b501a2b303b7e50197fb0007d100d7d30677d50207bc01010a01f2bf00e0002bc2110120071b722a1b52291b32286e82276f02266f42250080c854b08554322353b2245472221b92597a50dd79d2207952217a121f3671191b11471bb0030b0014bc50280af01e26600b5a101c26908326124fc1b24925d1d226325226525325f24e5ef21c5e721d5e10fb5f321b5d80d95d10fa5cf0dc5cd0c65f70c75c80db5be1b70b505f5b80862c00152bb03d2b901b2b703c2b501a2b303b7e50197eb0f97f319d7f71a07fb0007d100d7dc0217d30677d50207cc01d7c20357bc01010a01f2bd00920b0122bf00e00021005800903120e1ce1b40071b711a20d04772121a7311596cb1811b30806c12da05e06651c1d500818350c04b1b925976604f3671191b11475b80862c00152bb03d2b901b2b703c2b501a2b303b2bd0167bc01010a00a1050829a90c45f71955122d93bf0885822401bb003bc502826600b2632be25f3d325d3d25721662690830b53d19532b32651772611c276c2d79342d87861d37761d492421e1070e24160f29700992bf00e000c1a5d95c95bf5a021020a0af01e0bc97a1237cc0115c802951c2675340137e405410400a1070329450d45933d05721077403cf93d03958b0c07381bf7212180b502d41517c4131bb41124340f1ba40d16840b15191409f5620e171112420e02205e00905b01e50d1830091e04160f205d0087bd07cc1b00420b01210b016bc50022bf00e0002bd21005800900c00306c0050a76e30b76c00801b20071b519153c02c7ec07d99b1565e916d1b725d5340137e418899306f5e105d0ae0140b10891b10321b91960091e07bd07c1bb00300700651d01151505551302b5b902310b016bc50027cd0687c50ca7c309496b0b100094493c9152bd1070b40321887e501399306f53506c5e105d00200c0ae0140051210b108950f0485b90230091e07bf09d96b0b17bd07c00700610600a10b016bc500210502e6e31996bc0d700093c9152bd1b10b40321cc0091e07bd07c52402453c02c53401310b016bc50027d40c97ec15e7e40540002bd1b110502e12d25c00b26512e2630e326115325f15226913e26713d00041441241040e40c40a0b505f02d1e135e05e3673ce3653cd3633cc3613cb1b00071b31393b41272060221b71931b51ce20d02d9340383690333bf0885820447310961b91960091e04160f22130017bd07cc1b0041bb00310b016bc50022bf00e0002bd21020e20a05f02200b25d12d26512e2630e326115325f15226913e26713d0b402d92d0f557b2bf7283ca92902757706372409141517c4131bb41124340f1ba40d16840b15150d18391409f0091e04160f27bd07cc1b0045620e110b016bc500271114f2bf00e0009352bd20d05f02d11b1b11f65240245200177d40ee7d00ef9830e497f0465d110e5cd02f0ae0140b108951d01151907051302b50f0485b90237cd0687c91097c30947bf09d96b0b110600a1050547e501353502d50d1830091e07bd07c00700610b016bc500200093592c9289152bd0b402d00b26707526304026106a25d09e2650e825f0fe77704377a04c77e0e65c91230b001497b0bc0af02f7cc0115d00e45cc04651c2679820d597e02510400a10702d0091e07bd07c26908310b016bc50027e407300092c9289155352bd0b402d0465cd02f97e0ef0ae0147d10170b10895210e75b9023bc500296b0b10009289157e52bd1070b402d03a5350737e50e75200177d00ef97f0465cd02f0ae0140b518a5c10af5bd0985673c997303296f0499290275770637240aa7141b20b10895bf0995b90239710e296b0b110600a10502241517c91409f3bf0889340385620e1,
0x103206578e04193d03958b0958e70935e006f5350739921884160f27e50e7c1b004bc50280580092110122bf00e0005213bf2bd2671070b103211b1b11f652001752402451d01151907051302b50f0487d00ef7d40ee7cd0687c91097c30947bf09d10600a1050259830e497f0465d110e5cd02f0ae00c50d18392d0f59290270091e04160f27bd07cc1b00400700657b10a57705210b016bc50028d70cf8d302a0580092110122bf00e0003bd2bd2680b100c0e156310b71114d2060052092a520f15820d20c20b0ec05e1e7213001c1b004bc50020580092110120003b52bd03119b26706525d04d78e04176d0585e006f5cb17f5df1825c715b5bf09999218897d1289910c297918e9710e210600a1050547e501353502e1b70311b51ce20f12220d1ea20b0b493d03958b0958e70723b60324160f2c1b00410b016bc50020580092110122bf00e0003be3bc3b42bd2680b102c00c20f1351b711605f0c020d0ad7380a858a03993c0415e006f78f0659921885350737e50e75200330b503076704b26619b25d04d76d0585cb17f51d0115df1825c715b5bf0995b902397d1287cd0689910c297918e9710e296b0b110600a10502c50d1839290270091e04160f27bd07cc1b00457705210b016bc50028d302a0580092110122bf00e0003bd2bd2680b10ae00c0465cd04c97e0ef77b0787d10170009285202bd2671070b10330752661a17770435c912397b0bc25f0fe26106a25d09e7cc01177e0e677a04c51c26792d0f59290270091e04160f27bd07cc1b00457b10a5770525d00e45cc04653401310b016bc50028d70cf8d302a9820d597e0257e40540580092110122bf00e0003bd2bd2681050b10ae02c1911b400c53c02c5930ce7410f120a0052091332071737372d558916f5330a552f3d95150554131c893b1c07e315c7df0f87c50ca8e416226619b25d04d76d0580091e04160f22130015cb17f5df1825c715b5bf0997bd07cc1b00400700626908397d1289910c297918e9710e210b016bc50020580092110122bf00e0003bd2bd20e20c1b61070b40b100c0d71b00ac6bd12100400c0031266eb03350f0487bf09d1b919610600a0091e01050547bd07c1bb0030070067e501310b016bc500253502e00053d53252e2bd1b61b400c1501b20071b12861b91960091e07bd07c1bb00310b016bc50020006eb2bd1b61b403307d99b1565e90e57970d27ed02c26619b25d04d9450d476d0584160f25cb17f5df1825c715b5bf099c1b00426908397d1289910c297918e9710e2bc50022bf00e00059253c4123bd2bd1070b40b102c00520905b2070747380a858a03993c04178f06526619b25d04d76d0585e006f5cb17f5df1825c715b5bf09999218897d1289910c297918e9710e210600a1050547e501353502e1b51ce20b05105f1025692df5830901b703120f0ea20d28d8c53d88df1e53b80183bb0324160f23c100f213001c1b00410b016bc50020580092110122bf00e0003be3bc3b63b42bd2680b103219b26706525d04d78e04176d0585e006f5cb17f5df1825c715b5bf09999218897d1289910c297918e9710e210600a1050547e501353502e1b703120f0eb1b502220d1e205f1025692df8c52d158309093d0398df1e54160f23c100f213001c1b00458b09510b016bc50028e70530580092110122bf00e0003be3bc3bb3b63b42bd2680b103206c00200c0050a751302b7c309410600a1050c96e30b76c00807d502452502d1b20071b102e1b91960091e07bd07c1bb00300700610b016bc50020005352bd1b61b402e19820600520928320b0e9213001c1b004211012000bc43be20e20c1b703102e10400a10709d7be04850e12100400c00306c6e31990091e00070067bd07c10b016bc50026bc0d70005352bd1b102e15e7ed02c53d18f10400a1070947c202b5120a700400c0091e000700600306c7bd07c10b016bc50026e30b76c00800005355252bd1b302d05e3653d73673d63693d53630bd36109c35f09b20a1ce20f0eb0091e0c1b0047bd07c10b016bc50020580092110120003be3bb2bd20c1b50221a126106a77a04c92902757706372422c26707525f06125d05c77704378e0410b00140af05d93d03958b0c07381b95200177d003f5c9,
0x10007dc0217cc01d7c20357bc01010a01f2bd0020580092110122bf00e0000000071b722a1b52291b32286e82276f02266f422553b22454322354722279522179d2207a121f00818350c04b7660011b92593671191b11471bb003bc502826600b26908325d1d225f24e26124f2632522652535ef21c5e721d5e10fb5f321b5d10fa5cf0dc5cd0c60b505f5b80862c00152bb03d2b901b2b703c2b501a2b303b7e50197eb0f97f319d7f71a07d100d7d30677d50207bc01010a01f2bd0022bf00e0000b100100520f12420d14f20914e20714d20b10171010b56218c9141d94160f2213001c1b2495f70c70b505f5b80862c00152bb03d2b901b2b703c2b501a2b303b7fb0007bc01010a01f2bd0020580092110122bf00e000766001004bc500210b0160002bd00210320e00520d2a820b0ab2091b620713b74f2b45a11085f60c42680ed9a808210400a8fc2621070b154a0c896a0230091e05b80303c100f7bd07c0b40067670084160f2213001c1b0040580092110122bf00e000bc42bd10a00400520f12420d14f20b10120914e20714d71010b5621bc26800b26509a2630d82610b225f0c525d08426704b50d1830091e02130017bd07cc1b00410b016bc50020580092110120007672bd00816958a03957602793c05d92802f5e006f5cc04699204a97e02510400a1071172660060ae0140b100850d1830091e04160f22130017bd07cc1b00410b016bc50020580092110122bf00e0002bd0b400602220d1e23ba0181b40071b725d1b302d3b72635340133bf0773bd02a3b907f05f06320706e7e41888d205272406d99306f5e105d93d03958b16957602792802f5cc04697e0ef7d101752111b1b11f65240247d40ee51d01151907051302b50f0489830e47cd0687c91097c30947bf09d1b91960070065d10263b503110600a10500c50d1830091e04160f23c100f2130017bd07c0ae014c1b0041bb00326908310b0160b1008bc50020580092110122bf00e0002bd2660b400602e1b502220d1e23ba0183b72633bf0773bd02a3b907f05f06320706e8d205272406d57602792802f5cc04697e0ef7d10175210e71b725d5340137e418899306f5e102651d0117cd06810600a0091e010500c4160f23c100f7bd07c0ae014c1b00400700626908310b0160b10083b5031bc50020580092110122bf00e0005d12bd2660b40260513b80183bd0cf20a00520f15d8d610a7280a43bf0933bb0533b726305f0c020d0ad20905b20707457a0f55350738e60957380a892c10e7e50e75200177d00ef97f0465cd02f92902757716958a03910600a93c05d10500c4160f23c100f2130010ae014c1b00426908310b0160b10083b5031bc50020580092110122bf00e0005e15d12bd2660b402616958a0395760274160f2213001c1b004bc50022bc01f10b0197e405493c05d92802f5e006f5cc04699204a97e0250580092110122bf00e0002682661050af00c0ce5920d47410f19440e520a00520f15d7280a457a0f592c0e679713077f0fe25e00b25d09e77a04c20905b2070749290277380a857716958a03993c04178f0332651772611c276c0080af14820d04726707526304005b0267211a97770435730295c912397b0bc5e81568ce04e7cc01151c2675d00e49820d599a1923be02c3bd00c5e006f5cc04653401399204a97e0257e405410400a1070320091e04160f22130017bd07cc1b00410b0163b5031bc50022690830580092110122bf00e0002bd0b40b10080c126200b25f06125d05c2651772611c200078f76d26826603303720a00520f19f05d00820903320706e72406d57602792804c77b0342630404160f22130017770430580092110122bf00e000c1a76c5e95d15cd5c83bc26826620c0b10ae05a00812f25e1a126106a25d09e00077b76c5cd5c82682660ae03416c26000b2650e825d04d7960e59450d45930ce74110c77e0e692d0f557b0a472909225f12f05800921101200076c5e95d14172682662622090b103307877a04c9290275cc04657705297e0ef8d30777d101752103226619b25d04d76d0585cb17f5df1825c715b5bf09997d1289910c297918e9710e24160f23be02cc1b0043bd00c3b5031bc50020580092110122bf00e0002bd2681070b1,
0x110b71110156218c20a01e9142600ae0140b10015a101c4160f2c1b2495d80d95f70c75c80db5be1b70b505f5b80862c00152bb03d2b901b2b703c2b501a2b303b7fb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4293983232 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4293983232) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4293983232 12 c_Sw_m5s4_4293983232 (by decide +kernel)

theorem lb_m5s4_4293983232 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4293983232 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4293983232 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4293983232

def f_2 (x : Fin 5 → Bool) : Bool := (4294626304 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294626304

def f_3 (x : Fin 5 → Bool) : Bool := (4294638592 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294638592

def f_1 (x : Fin 6 → Bool) : Bool := (18446743854581284864 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4293983232 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4293983232

def f_4 (x : Fin 6 → Bool) : Bool := (18446743854665170944 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨1, by omega⟩ false ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938392351171417107331022848 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [8, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98825__k8

theorem PEqualNP.Outside.V_meta_98825__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351171417107331022848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351171417107331022848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98825__k8.upper, PEqualNP.Outside.V_meta_98825__k8.lower_0⟩
