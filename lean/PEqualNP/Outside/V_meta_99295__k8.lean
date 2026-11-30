import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99295__k8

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

def f_m5s3_4034920448 (x : Fin 5 → Bool) : Bool := (4034920448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4034920448 : List ℕ := [0x1000000000000000000006ca110000084800000007c50d63000000000000000000000000000000000001f70000000000000007c80000000000005dc000000000000000000000065d966559464c0000000000007740000000001de0000000000001c6000000000000000000000000000000000000000000000000008c0000000000000000d0000000000046800664000000026800660004d40052c0000000000000000000000000003a800000000000000000000000000073c000000000000000ba001a1000000022d0000000000000000000000000001aa7400000000000000000000000000000000000000000000000000000001a90000000000000000000000000000000000000000000000000000000002164500000000000000000000000000000000000000000000000000000000000000000000438005580000000000000000000000000000000000000000000000000000000000000000000000006083000000000b02bc00000000000000000000000000000000000000000000000000000020200000000000000000000000008c40041c0000000000001840041434000b50000000000000000f000320004e0000000000148098004d00074c0000000000001ec00878003f0000000000000000000000000000000000000024400144000000000000000004800000000000000000000000734003ec000000000000000001180000000134005c000000002a4000019100000000000000092c0000000000000000000000304000000064000000000000000000000000000000000000009280000000000000000000000710000000000000000000000049800000000000000000000007140000000000000000000000000000000000000000000021047c000000000000000000018f16400000001a000000000000071c000000000000000000000018c00000000017100000000004c000000000000000000000d91d4870e4151002f0b80088400000fe00000000000000000000000000000000000000000000000000000008e1878dc4814c00000000000000000000000000000000000000000000000000000000000000000000010900000000002fc001743a170320c400000008740087000000000022009c000a40018800000008600085c00000000000000000000000000000000000000008e000000000000000000000000000000000000000000000000000000000055308000000000000000000000000000002450000000000000000010f0000000000000000000000000000000000000244002390000000000001b3000008f8006a00068d086880000000000000000000000000000000000000000000000000000000006bc00000000000000186000005f4000000000000001ad0000000225001800014f000000000000000000004ac000000037800374dc36c00000008900088c00000000000000000000000000000000000bd7f46a214000000000000000000000000000000000020800000000000022f00000000002308634cd24e8000000067c846f0001c0e41bcd61480000000525eb0000000000000000000000000002270000000000000006ec00001e2001e14f80000000678ce2f80000000002260000000000908009040000207001ea0000000000000000000000000001400000000000000006e8000011b000000000000000000006e400000000000000000002060000031400781df4713b2240000000000006e00000000001180000000000001e966c002919a44d12444b3064230180b03c0402411,
0x15fc00388001dc0006c69000000000000235240000000087c000006e0b06d39c0000000000002863629c00000000000000000000000000000000000000008f00000000000000000000000000000000000000007e0000017c00000000000000012c000000000000000000000000000000000000000000918000000000000000004a110000000000000000000000000000000000000000000154000000000000000000004b8000000000000000000010a69000000000000000000000000000000000000000000000000000000000000000001b184c000017e001897e400001fc6200000000000006b80000000001030000000150000000000000000000fd4b00000000000005880000000000003680000000000e90022200000000000000000000001db000000000000000000007700034541001c200000000001100000000000000000000000000000000000000000000020c000000000000000000000000000000000008c8000003f518a0000000000033cbb00000000008cccb45800000e03300000136179170014c001f000000002145280000000000000000000000000000000000000534008ac000000000000000006f80000000001420000073800000000000000000001ac1ad190000000000000000022a8b000000000000000000900000000082def00000494000000000000000000000000000000007b000000000023f000000000000000000006fc000000082800000006ada00000000000000000000070400000000000000000000000000000145824000000070000000007f8d42480045400002152f000000000000070c00000007b800000000019d00000000007b4000000067000000000003b0000000000000001c400001000000000000000000000000000001d900000000000000000000001d8000000000000000634330007f000000016959c00000000000000000000000000000000000000000000000000000000000000000000000000000430000000000000614000000040814000581d16e0d4731c8001e80032800000000000000000078003240000000001fa0000013800000003bc00000003b00000000000000000000000000001e0000000000000000000000049000000000000000000000004c800000003d00000168000001280033400000000000000000000000000000000000000000091c000000000000000000000020400000003e56d00000000000000000000000000000000000554000000000000000000000031c00000000016c00000598002e0000000000000000000000072c0000000000000000000000000000000000000000000000048c000000000000000000000020192769336118324cf13ac007300000000000000000000000254000000000000000f0594003180000000000007ec0000000000004f000000000000000000000005d9755d1735c800000000000000000000000000000000000000000050c8d001ff5105b1240000000000000000000000000000000000000000000020300000000008100000000000000000000000000567d03d4fcd8000002a0008d00000000000000f8e1275f54a8e322000180005380000000000000000000000000000000000000000000000000000000000000000000000007cc0000000000005e0000000000000000000000000000000000000000000000000000000000000004a40000000000000000000000000000000000000001f6000000000000000000000000000000000006940000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ee3c00000000000000000000000000000000000000000000000000000000000000000001528f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cd535c00001040b4000a0360e00078de8001e5799e7000000000000000745e4000000000000000000000885f748f83d4f33b9b76d8f72b4f23b4000016b000000016a000003d8000000000000000000000000000000c426c9e2709f30c00001a74b57b2dca328866699b05ea0d5e4000000000000000004e61b4de1a8648b2648a3a0b9298a58a2296f56f2b06404ce63955e2a8b101403000005741802808000005801d04016000df1f0010006700000001d5000000000075000000000000c0000000000000000000000000000000000000000002000000000000000b6000000000057002000000002100000000000000d000000000000041000000000000000000000000009400000000011e00000000002c8000015b05c00000000000000082000000000000243000000000000097000000000000000000000000054c00000000007d0000000000474000015a6d40000000000000000000000000c0000000000007c00585596d0000000000037000005612f0000055c075900058c9600000000000000040400000000000000000001d700000000000000000000758006040000000000000001c080000000000000000000000000000000000000000000000008040000000000000000000000000000022e41800000430000093000000000482400000000000006c130000000051c00000001141a0000000000000000000010800000000000000000000000000000000000000005a1e400000000000000000001220000000000000003e8002d00000000000000000013c2b0000000000000000008300000000000000000000002490000000000000000000026000000000000000000000000000000000000008e80092000000000000000094001c80000000000000000000049c00000000000000000001c900000000000000000000000000000083c000000000121000000018e000002b8501f800000000000000000001ca0000000000000002ac655440000000000000000000131000000000e57c004f47600000000ff000000020e62c000000000000000000000000000000000000000000000000000000000000000018a000470a8000000000000000000000000000000000000000000000000000000000000008140000000000000010b0000000054,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4034920448 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s3_4034920448

def c_Sw_m5s3_4034920448 : List ℕ := [0x13fa2a62a42a215700810619c00401000304357b06954611700042b3f615500800610519b54419a00401000304357b08400042b3f415300800610319915800e15711215511115311000054315c15a0fd00e15305115508356d11656f1150020101570b800903a5430f36be1986bc19700511415d00f00709115909869a11300093241e41c3fa3f22a715a0f300e15711215511115311000054315c15a1580f31962aa0222a91952a71942a51932a31920006d02ac0f010b76b10547610a61a1060580080570684740137680110aa0030ad05960e0502020051ff0f02070212010b41fd0ae1fb0ab0b10ea34f0925c610874319105d0ef5c503905b0079870a94cb0b54c80014bf0242090040af0027f00009db15600044e3572041ad0920b46180230aa0030ad0826061904c80014b70810af0027f00009db1560002010b00b418f60309775208045e10f0580080570684740137680110aa0030ad04f05d0ef5c50395ae10e5f206705b0079870a94c80014b30964a301e0af0027f00009db1560003571ff1ad0b00f018e5f218d2060052030382010141fd02e1fb02d1ff0275ea00d4a301e49b0062090047f00009db15600044e34e2040b10ea0950b002162810d2060ad2050f377218c3fa10c3000182ff18b48418a47e1896ee18876a10b74a0b747610a4561090580080571875d40fd5ce18659f1852fd0b605d0ef5c61085a610774207f30301705b0079870a94d80667f00009db15600044f3572fa2f82f61ad0ad0052031061ff0672010b461b1055f307d6180230aa0031fd0ae1fb0ab0b110334f1840ad0ad35318335118234d0f034b0ea4cb0b54c80014a301e2090040af0027f00009db15600076b74b7432062040ad0052010141fd0351fb0371ff02720302c5ea00d49b0062090047f00009db15600035235034e34c34a2062040b110318162318042a07e3541030b00030ab07d0ad0ad5f20584d200b4a301e0af0027f00009db1560007737433fb2050f30574211043541032040052030382010141ff03f1fd02e1fb02d2070566190425ea00d0b00030ad0aa73e09444a10259b17f76810147417e0ab1007790ff4850fe5d40fd5c50394d80664c800149f03649b0062090040af0027f00009db1560003571ad05d0ef17d59f17c05c00805717b1a600a1af17a1ab1791a91787071770590fc6e81761ad0651b300905b0079870a900046744e4482f71b00ee1752fe0182fd1742fb1732f91722f71713030179870a90007243000af0af62201f0aa0030ad0645ee1704d200b49f0360af0027f00009db1560001fd0b00ae0ae62201f0aa0030ad04e60816f4d200b4b90160af0027f00009db1560001fb0b00ab0ee7630416120fb1fe0052030fa1fd0af1fb0ae2010b460b0b362201f6180230aa0030ad0f975a0f30b100d5eb15a3520b235115934f15834d0ef34b15735716e2070ab3550632050129320a94d200b4c80014c30404bb0b149b0063590b02090040af0027f00009db1560009870a90122040052070ab9320a92030382010141ff03f1fd02e1fb02d2090049db1560009875eb15a00520101420302c1ff0271fb0371fd0355ea00d0b00030ab01176916d3530f875216c0ad09374c16b34f15834d0ef34b1572070f72050f64c80014ad07c49b0062090040af0027f00009db1560009873511590051fd0af1fb0ae62201f1ff0f50aa0030b100d5eb15820316a2011690ad0ad2070f42050ac7420924d200b4a301e49b0062090040af0027f00009db15600098734f1580052050ac2070ab2030382010141ff03f1fd02e1fb02d2090049db1560009875eb34f1580052010141fd02e1ff0271fb03720302c5ea00d0b00030ab01b7731683530f375b1670ad0aa73e0ef34f09234b1572070f22050f17430f04d200b49f03649b0062090040af0027f00009db15600098734d0ef0052010141fb02d1ff0271fd03520302c5ea00d0b00030ab01b7731660ad09374c16534d0ef73f1643530ee34f0922070ed2050ec7630eb7430ea4d200b4ad07c49b0062090040af0027f00009db15600098734b1571637ee1624461617ed16005a15f7f100649a15e3fa09100607b9320a998615d0ae15c7f315b7eb15a7e91597e71587e51577e31560009db156,
0x10b00fa60b0b32020051ff0675f307d0aa0030ad0f92070212010b41fd0ae1fb0ab4bb0b14a301e2090040af0027f00009db15600075b7433572040b00b10ee1a71091a911205d11145f0807530976020c040a12444f07f74307d5f20583fa1146aa1cf69a1132a60222ab1ce6b31cd4131cc60b0b375a1314661162a90b944d1cb4551ca4511224691237411c97491c87451201ad1184590c674d1c775d1215f01c62a51c55f81c45f411e5fc1c360c11f3f81c26ca1c14001c03fc1bf4041be4141bd4490c573d1305ec12f3f410347101d47e03242a02f47401342003376501977201b62201f7680116180230aa0030ad04461402541c05d00401000310a2a31bc56f1bb5641ba5541b95501b85481b73560b23551b634f0ac3510f63531b534b0ec34d0f10b100d2ad01c0070155eb08657b08456c05154c0c454b0884d200b4c80014c500c4bd11d4bb0b14b30964ad07c4a91b44a50bf4a301e4a11b349d12e49b0063590b00af0027f00009db1560009323f220515a1530080ac0182fb09b2f909e2fd09d2f70c23010c32ff09a1b00ee3030179870a900047547046846745044e44841d3fd1ac1a81a605c0ee12c2f80182fd03c30103d2ff10b71401a71106c05600805902b5c00261ae00a1ab1152f70ee2fb1103030171b300905b0079870a900047547046846745044e44841d3fd1b01ac1a81a605c0ee0be1b000a1af05c1ab05b1b30099870a90005c44211ac1a81a60be1b25a912d05800805706805d0ef5c503905b0079870a90004754583571ad11800a1b10be1af05c1ab05b1a90311a70305c505305c1161b30099870a900047f47547046645044c44842141d3fd1ac1161161a71091a911200047f47547046645044c44841d3fd1ac05c1160183010c32fb09b2f909e2fd09d2f70c22ff09a1b01163030179870a900047547046645041d3fd1ac1a81a605c1160182fd03c30103d2f70872ff10b71401a71106c05600805902b2f912c5c00261ae00a1ab1152fb1103030171b300905b0079870a900047547046645041d3fd1b01ac1a81a605c1161b16f11b03000182f91af5a01ae2fd03c2f70872ff10b71401a71106c05600805902b2fb1105c002830301705b0079870a90004754704503fd1b01ac1ab1a81a605c1151ad59c1ac0580080570295cf04705b0079870a900047f44c1a905c11200805702905912b5cf05259812a05b0079870a900047f4481a705c1090182f909e2fd09d1b000a1af0261ab0282ff09c2fb1292f70873011281a90541a70c15c102b71106d6ff1275b504a05810946504975902a6080454101ab05d1111ad1074570b774b1265fa1254021aa6b00b945f0807530976020c040a1246aa1a96a21a846912345112275d12147101d47e03247401374512060c11f76501977201b7680115f411e6140253030171b30099870a94d200b4c80014c500c4bd11d4b90164b30964ab11c4a50bf7f00009db15600045442141d4153fd3572a92050ab0050b900a1b10be1af05c1ab05b1a90311a70305c50531b30099870a900047545e4504211ac05d11100a1af0261ab0285c106c71003d3000182ff10b2fb1101b11a75a71092f905a2f70482fd03c1a90471a705271e04671401a5ce0290560083030171b300905b0079870a900047f47547046845641d4154031ac05c0581091a61ae00a1ab1a51b30099870a90002fb1b01ac1a81a605c11000a1af0261ab0285c106c71009c1b30099870a90004702ff1b01ac1a81a605c05710b1a46f71a33000182fb09b2ff09a1b000a1af1a21ab1a13030171b30099870a90005a74564032fc2f82f61ac1a81a60571091095a610705800805706805d0ef5c503905b0079870a90004754563571ad1071a02a40222ab0996bd1162a90b96b11182a70f341f03b41d02541104561706b61504460904e0ac0030ab01f56c0515600bd62302f15200e0b100d2ad01c15d00f42b0431590bc15508315711b5eb0863fb0bb4d200b4c70204c500c4b901649b0060af0027f00009db15600093257a56e56555554a5493f22a220515a00310a19f0040100030ba57108555211a00042140215900800610811556e19e6be1192aa0222a90b96b111800201000506a56019d2ad01c00709100093241e410,
0x176401d46e0a047006d0580080570b96fe1286eb1f66fb1f51b109a05d0b22fd1f42ff1f32fb13e7061f26e81f16ee1f070e05f41a1ef40a1ee3f71ed3f41ec4071eb2f70482f90d771e14271003d71505530009d35509120509b42103e5700d156b1ea55b1e93fa0d354b13a5461175451e841214156307d42a14041c0cb57b06956d0d555613f3f203a9330de15400e5430fd3560b01b300905b0079870a94c800149b0062090047f00009db15600015c15a15815615200907d0ad2f70651ac00a1af0dd1ab0dc1a90db1a70da1b109a5960d905d0564460d820600520101444e0ea1ff02720302c1fb0371fd0355ea00d0b00b30ab01135307334f03434d07234b0717690132fb13e2f90d747501a3560b01b30099870a94c800149b0062090047f00009db1560007146fa6ea2040570b904461409e0ac0032070213560b04c500c0af0027f00009db1560002040b00aa0b31e71ae00a1a71e61a91e51ab1e41ad0ef1b10d63560b01b30099870a90002fe2fc2fa2f82f605d0090b21e31b109d00093235430020409d09a05d1e20003001b109d0750ac0030ab0235ea0740b10d46190334c800149b0060af0027f00009db1560004203f320500909b0052010141ff02720302c1fb0371fd0352050d45ea00d0b00030ad13c73a13b3f203a5430fd15d00f0ab01135307334f03434d07234b07193307b76905700709f42103e15b06f5700d156d0d520705e4c800149b0062090040af0027f00009db1560003551550090911e115800e1551e015313d00056315c15a15607d0ea2050d40b00030ab01134f0347690570ad13c42103e73a13b5700d23f203a15600e5430fd15b1df1591de44f07f74313215d00f93307b00709115513a15308854a0d33560b04c800149b0060af0027f00009db1560003fa35500906706393200f15c00e1590bc15b08b1570d21550d115313957b0d057103e00806742a07e42005777201b7680110aa0030ad04e60804c4d200b4c80014b90160af0027f00009db1560003552041ff0b006313815a00e2aa0221571062a51dd2a31dc2a70b26cc1db6ce1da2a90cf1590851550696c00ce5700ba57a04300201000509d3fb1d942e1d842c1d715309b74307d41f0c94110cc41d0c87761d67741d534f0f55f206742a07e42005776704b75902a76501977201b7680110aa0030ad04e2ad01c15d00f00701561409e61613760804c20705e9330634d61d44d41d34d200b4c80014c70204c500c4b90164a301e0af0027f00009db1560003552041ff0b00080670703f20f35430fd15d00f15b13600093241e41c3fa2a70030b20052030c71ff04c61704b60902a7660c97580cc41e0ca41006a56e0835600cd15400e1590982a609d15b06f15706e15305156d05d41d0c87650190aa00315d00f0ad04493306361409e2070212010b41fd0ae1fb0ab3560b04c70204c500c4b90162090040af0027f00009db1560003fa3552040b000800509d1332020051ff1d22010b41fd0ae1fb0ab2090049db1560006142062040b009e0222a908a2a508915800e1550cd56106a4110cc75902a60804c1fe00520309e2a31340aa0030ad09d2ab09915b06f15706e2ad01c15d00f6bd13556d05d9330632070212010b41fd0ae1fb0ab3560b04b90162090040af0027f00009db15600041c3552a62041520b000800509d0222a908a2a508915800e1550830090cb15b06f15706e15305156f0ca56d05d41f0c941d0c82ad01c15d00f76704b7650192ab0992a31349330636160c76141334c70204c500c7f00009db1560006bc3552a62030ab00509e0052030501ff0672010b41fd0ae1fb0ab60f0595f304f4bf0244a301e2090047f00009db1560002062040b00ad09d0052030501ff06760f0595f304f2010b41fd0ae1fb0ab0ac0030b10ea0ab01b44f07f77307e74313242b0433fb0bb00201000505d20705e57b08456c05154b0883560b04d200b4bf0244a301e2090040af0027f00009db15600041c35534e20415300800609b06c05600805906d05b0079870a90007115c147005c06c09b2fa0182f909e2fd09d2f70c23010c32ff09a3030179870a90001b105c09a0b23531d13510f734f0f434d0f234b0ed35505e2061d09870a93590b09db156000356,
0x11b01ac05b0052030501ff04c60f07860902a75e07775804946a08e46404a5ba08d5b40541a800a1af0261ab0281a70611ad0395c102b5c40e105800805701a71505530009d47101d35505747401376501976801161409e0aa0b32070212010b41fd0ae1fb0ab0b107f1b109a3560b01b300905b0079870a94c80014c500c4bf0244b90162090047f00009db15600093242b4204133fc3fb20405c07f00a1af05c1ab05b1a90311a70305c50760580080572121ad0ad2fb2112f905a2f704871e1426f121045020f5f420e44e0ea34f03476901330009d47506035505e2060052030382010141ff03f1fd02e1fb02d1b109a6190425ea00d3560b01b300905b0079870a94c80014a50bf49b0062090047f00009db15600093242b3fc2040b105c07f0ad2fb0a22f70651ac00a1af0dd1ab0dc1a90db1a70da2f90e25960d97100e605600805920d48510d7240af44e0ea34f03476901347014747506005d0564460d82060052030382010141ff03f1fd02e1fb02d6290956190426141465ea00d0b007e3010e542009f2050121b10e400607b93200f3560b01b300905b0079870a94d80664c80014c500c49b0062090047f00009db15600015d00907e0be1a90311a70305c50534740137680110aa0b31ad0ef20501205c07d3560b04c80017f00009db1560009334210b007e0052030501ff04c60f07860902a75e07775804946a08e46404a5ba08d5b40541a800a1ad0b62fc0182f907e2ff09c2fb1292f70871af0261ab0281a706171106d5c102b05800805707d47101d7650190aa0b361409e2050123010e52070212010b41fd0ae1fb0ab1b109a3560b03030171b300905b0079870a94c500c4bf0244b90162090047f00009db1560009330b005c07d20c1a800a1ad0a11b30099870a90002f91b01ae1aa1a605c07e0182ff10b2fb1101a90471a70522f905a2f70482fd03c1ad0395ce02971e04671401a5c406847101d47e03247401376501977201b76801161409e0aa0b32070212050123010e51b10e43560b03030179870a94d200b4c80014c500c7f00009db1560009330b005c05707d1046190420b00030ad0750ab01f5ea07462302f20407e42b0d042520b40b20a4032093fc20842014541c0cb57a0bc57420755a20655211a54d20557108556d0e315807d1570673f203a5430fd9330de4d200b4c800149b0060af0027f00009db15600015c15a1520090670be1a90311a70305c50760580080572041ad0ad2f72032fb14371920247820161c20044e0ea2f90e234f03471f08c71003d76901330009d47506035505e05d0562060052030382010141ff03f1fd02e1fb02d6190425ea00d0b007e3560b005b0079870a94cd1ff4c800149b0062090047f00009db15600093242a42442141d40a4023fd20400907e0be1a90311a70305c50531ad0ef05c00805704605906d71f08c71003d30009d35507e42014557108515807d47101d47e03247401315b06f15706e1530c476501977201b76801161409e15d00f56d0df54d1440aa0b32070213560b005b0079870a94d200b4c80014c500c7f00009db15600093242a42441d40a3fd2040b000907e0052030501ff04c60f07860902a75e07775804946a08e46404a5ba08d5b40541a800a1af0261ab0281a70611ad0395c102b5c40e105800805701a47101d47401376501976801161409e0aa0b32070212010b41fd0ae1fb0ab0b107f1b109a05d0b22f90d72fd1fe6ef10c2ff09c2f70872fb1437110e071505571f08c30009d3550673fb1fd42b0d057a1fc20509b42103e5700d254a11b41d0df56c06e3560b01b300905b0079870a94c80014c500c4bf0244b90162090047f00009db1560009323f315700906700a1af05c1ab05b1a90311a70305c50760580080571fb1ad0ad44e0ea34f0347690134750602060052030382010141ff03f1fd02e1fb02d1b109a6190425ea00d3560b01b300905b0079870a94c800149b0062090047f00009db1560006ee2fa2f82f62040b105c07f00a1af05c1ab05b1a90311a70305c50764750602060052010141ff02720302c1fb0371fd0356190425ea00d0b00b174207f34f1fa75a1313530f834b0eb34d1f91ad0ad44e1f873c0c54480fc4661f775208045e12776204d,
0x147101d76501961409e7781001b005b4210be1a90311a70305c505305c04c2070211ad0500aa0b300903a3560b04d80664c500c7f00009db1560004752040b002109244f0ad2fb0a22f90a12f70653560b09870a90002041ad05000a1af0261ab0281a90541a70c15c102b5b504a05800805707b30009d35506347307976704b61613746f04d7630416120fb46504975902a60804c1fe00520305093307d2010b41fd0ae1fb0ab47101d47e03276501977201b61409e1b109a0aa0b32070213560b01b300905b0079870a94d200b4c70204c500c4c30404b90162090047f00009db1560004752041ac0b005c04c05115505742a08c15905e41b05f41d03d41f0a770f0a671106c71308f5be05d5c006e5c206f42005515b0670070151b109a5ce02971e04671401a00093247f47547247046e3011ac05c05707b0c761704b76607947208f7120a741e05715405141b05f70f0a646f04d76304161221d15905e42a08c42005541d03d30001871106c2ff10b2fb1102f905a2f70485be05d5c006e5c206f1a90471a70522fd03c71e0465ce02971401a05600805903e46b07775f07860e05047e0321b109a15b06700701577201b3560b030301705b0079870a94d200b4c70204c30404bf0247f00009db1560009324754702031ac0ab05c05021c1ae00a1ab21b1a90471a70521b30099870a90005cf5c21b01ac06f00a1a90471af0261ab0281a70611b30099870a90005cf5c01b01ac06e1382aa0222a921a2a71362a52192a32182ad01c00903a00093215b0671350040100030ba6bc0995710852aa0222ad01c0070152a908a2a70982a50892a30e700903a00093242141c15905e0ca56e08300401000304357b06900903a00042b41e15500605705c2a50a52a30a415600e1530842a90cf57a0436c00ce0020100050513fb05715d00f00701500903a00093242b42141c41a15a1581540512171ae00a1ab2161a90471a70521b30099870a90005cf5be1b01ac05d14a6bb1492aa0222a70b856a1482ad01c00903a00093241a2a82a42a215700305c06e15600e15305156d05d00041c3fa15c15a1581540050510bb54b08800201000505d56c05115200e15705715d00f00701500903a00093241c41a3fb15a15815405721569a2142a80222ab14a6bb1490020100052132ad01c0070152a70b82a50a52a30a456a14800903a00093241a3fb15705708d5bb08e1a800a1af0261ab0281a70615c102b1b30099870a900047046a1b01ac05903e0052030501ff04c60f07860902a75e07775804946a08e46404a5ba08d5b40541a800a1ad0395c40e11af0261ab0281a70615c102b05800805701a71505530009d35505747101d76501961409e0aa0b320509b42103e3f203a57008b5430a376810193307d1b109a05d06715a05c47405e2070212010b41fd0ae1fb0ab0b106f3560b01b300905b0079870a94c500c4bf0244b90162090047f00009db15600000903a09b42103e3f203a20400557008b5430a32070602030382010141ff03f1fd02e1fb02d15a05c47405e6190425ea00d4c800149b0062090047f00009db1560000b100906f0ad2fb0a22f90a12f70651ac05b5c50760580080570e64701477110e041d0df30009d35505e44e0ea61414693307b56c06f20600520101420302c1ff0271fd0351fb0375ea00d0b00b300709f20509b42103e3f203a1b109a57008b5430a30ab01135307334f03434d07234b07105d06715a05c7690133560b005b0079870a94c80014c500c49b0062090047f00009db15600047400905e0052010142070561fb0371fd0351ff02720302c5ea00d0b00b30ab01135307334f03434d07234b0717690134750535c405b1b10d620509b42103e3f203a57008b5430a315a05c1ad0ef3560b04c800149b0062090047f00009db15600005d0090670052010142070561fb0371fd0351ff02720302c5ea00d0b00b30ab01135307334f03434d07234b0717690134750535c405b1ad0ef1b10d605c07f4121413fd14442a1403fa0d320509b42103e57013956313d54c0c457b08454b0881520679330de3f203a5430fd15d07e3560b04c800149b0062090047f00009db15600015a00905c05c1ae00a1ab05b1a90311a70301b30099870a90005c4,
0x115b06715d00f9330121b109a20402105d03000903a3560b005b0079870a94d200b4c70204c500c4bf0244b90164b70814a301e49f03649b0060af0027f00009db1560004751ac1a90b00280bd56106a0040100030703f20ac15200e15715130103d71106d47101d76501961402541c0511551053f70625ef15041b02873e09441104542a02f42003360902a15902262201f6180230aa0030ad23944a14f75804946404a5b405474e15445a1535aa23859a14e5430fd15b06715d00f0070151b109a93301205d03020402100903a3560b04d200b4c80014c500c4b90164af15249f0360af0027f00009db1560004751ac1a90b005902801000307000506a3f20ac5600bd15200e1551051571514110453f706230105f60902a5ef15070f0a075804973e0945430fd46f04d46404a44a14f15b06715d00f00701542a02f7630415b405459a14e93301262201f61207a00903a3560b04d200b4c30404b901649f0367f00009db15600041b2051b01a91580ab0590282371ae00a1ab2365cf03c05800805702841d02561501976401d4700261590220aa0030ad0532fb1101b109a20402105d0303560b01b300905b0079870a94c500c0af0027f00009db1560004751ac1a81a60b002604b61603b41e05776607915405141b07a61304176204d46e2354722345be05d5c206f42a02f42003315b06700701562201f6180239330123560b04d200b4c80014c70204c30407f00009db1560005cf41c2051b01ac1580ab05903c08f47307976704b61603b41e05715405141b07a61304176204d46e0a671223370e14d2fe0182f70483010e02f90e22fd03c71e0467100e65be05d5c206f5ce02971401a41d02547e03242a02f47401342003315b06700701561501977201b62201f76801161802393301276401d3560b03030179870a94d200b4c80014c70204c500c4c30407f00009db1560004712fa2051b01ac1580ab05702804d46e0a676304170e05f61207a41a05115505741f0283000182f905a2ff10b41d03e5be05d5c206f2fd03c2f70485ce02971401a71e04605600805902b5c002647e03242a02f42003315902277201b62201f61802315b0670070152fb1101b109a0aa00393301205d0300ad0532040213560b030301705b0079870a94d200b4c80014c30400af0027f00009db1560004754701ac1a81a60b00260a771308f47307976704b61603b3560b04c70207f00009db1560005c341f3012050ab0570280261ae00a1ab0281b30099870a90005c01b01ac1a81a602606c5c006e71003d3000182fd03c2ff10b2f905a2f704871401a2fb1101b109a71e0465ce0293030179870a900047f47547041d1ac1a81a605c05703e0a730001871308f2ff10b2fb1105c206f1a90471a70522f905a2f70482fd03c5ce02971e04671401a05600805903e46b07775f07847307976704b61603b41e23260e09041614c6be1196b60e92aa02200401000314b2a908a2a70982a50892a30e756d0e347101d7650196140252ad01c00701541c05e9330121b109a47e03242003320402105d03077201b61802300903a3560b030301705b0079870a94d200b4c80014c70204c500c4bf0247f00009db1560004751ac1590b00ab0222314232306c222f57222e61b22d00201000514c6b60e92aa0222a908a2a50892a30e715800e15703115504c2a70f31530ac15b0672ad01c15d00f00701593301241f03b41d02541709041104540f0a83fb0583f70623f307420402161706b61504460f05960904e6070825f304f5ef0645eb07500903a4cb0b54c70204c500c4bf0244b90164b70814a301e49f03649b0067f00009db1560004751ac1a81a60b00ad05322c6af22b2a80222ab0e96b722a0020100052292a32282a522756622655e2252ad01c00701500903a00093241640e3f62a615504c1062a50a52a30a400903a00093241e4103fa2a615703110244b09473f0aa59b2243f70625ef0640ac0030ab0236190334210be1a90311a70301b005b1ad0ef5c50532040213560b04c800149f0360af0027f00009db1560004750b005d03022315600e1532221550d55812211590e356c14b0020100050e843122041c21f5d50fe5c021e4840ff6d00f015b0672ad01c15d00f9330e400709f,
0x100a1af0dd1ab0dc1a90db1a70da5960d90560080590765c405b1b109a05d0564460d820600520101420302c1ff0271fd0351fb0375ea00d1ad0500b00b32050020ab01135307334f03434d07234b07176901347500b3560b01b300905b0079870a94c800149b0062090047f00009db1560000000f32a604c41f03b41d02541709040f0a83fb0583f706261706b61504460f0596070825f304f5ef0640ac00315b0670b100d5eb08693301215400e3f300f0ab01176901347500b3560b04c80014c70204c500c4bf0244b70814a301e49f03649b0060af0027f00009db1560002050020e84311550040106290950030706d00f00b00030ad0755430fd2ad01c15d00f0070155ea07415b0679330120ab01176901347500b00903a3560b04d80664c800149b0060af0027f00009db1560003f320500f00e15905e15703142003341104561824b60904e1530ac2a70f341f03b41d0253fb05861706b6150445f304f0ac00315b06715d00f0b100d9330125eb0860ab01176901347500b00903a3560b04c80014c70204c500c4b90164a301e49b0060af0027f00009db1560003f220515400e0100030700050e85430fd6d00f015b0672ad01c15d00f0070154311553f20869330122040052070602030381ff03f1fd02e1fb02d6190422010146290955ea00d0b000b00903a4d80664c800149b0062090047f00009db15600047500b01830105f2ff14d70f0a046f04d76304161207a41a05c2a90cf2a50a52a30a46c00ce15600e1530ac3f307000201000501b15910815501a40d24a40b0c040724940312542a02f6052486030975ff2475fb12662201f42003361802375424675208074e1540aa0030ad09346024545e10f45a15374a0b774c0c60580080570684561074581182fd0b62fb0a22f90a12f70655c50395b02445ae10e5aa24305d0305430fd15b06715d00f0070159330122040501ac01900903a3560b030301705b0079870a94d200b4c80014c30404b52424b30964af1524ad07c4ab11c0af0027f00009db1560004750b000b24115600e15324055d23f00040c40a15c15a15815400501b04300201000523e57b06955613f00903a00042b40615500601a06a5600cd41104560902a00401000304357b06915401915902275804942a02f62201f0aa0030ad09374c0c645812d46404a05800805701a5b40c15a823d1a60261a90280070159330122040211b109a05d03000903a3560b005b0079870a94d200b4b90164ad07c0af0027f00009db1560004751ac0b001923c15600e15310330105f70f0a046f04d76304161207a41a0513f512f41d0256150195ed13076401d73c0c547002b44812b5c006159812a15b06715d00f00701542a02f42003393301262201f61802300903a3560b04d200b4c80014c500c4c304049d12e7f00009db1560002051b01a71581540ab05901905530023b42105e15800e15504c1570312a70f31530ac41f03b41d02541709041104540f0a83fb0583f70623f307461706b61504460f05960904e6070825f304f5ef0645eb0750ac0030ab01b77303247f0295cf05271401a15b06715d00f1b109a93301205d03020402100903a3560b04d200b4c70204c500c4bf0244b90164b70814a301e49f03649b0060af0027f00009db1560004751a70b005701a23a30105542105e15800e15504c1570312a70f31530ac41f03b41d02541709041104540f0a83fb0583f70623f307461706b61504460f05960904e6070825f304f5ef0645eb0750ac0030ab01b77303247f02971401a0560080590285cf047]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4034920448 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4034920448) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4034920448 12 c_Sw_m5s3_4034920448 (by decide +kernel)

theorem lb_m5s3_4034920448 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4034920448 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4034920448 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4034920448

def f_m5s3_4169138176 (x : Fin 5 → Bool) : Bool := (4169138176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4169138176 : List ℕ := [0x1fe80001ffe7003fc000000000009c000000000002dc00a1800000000000000000754000000002da0000000000000002d800000000000db80123239148640000000000000000000000000000000000000000000000000052a920000000000000001051ff0ea7c0000000001e3d580000000000000000000000000000000000000000000000000000000001e5d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a580000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000038200000000000000013e00000bc0000003e1ee00e2002603c00001ec00000000000200010800005900000000007600418000000b18000000000000000000000000000038434002c400000000000000000000000000000000000000000000000000000000004d7007a000000000000000000000000000000000000000000000000000000000000000000000000000000001a3c5c212e0f0a8502600000000000000000000000000000000000000000000000000000000000000000000000000338000000b280000000000000000000000000000000000000000000000000000000000000000000000000000004d800016600000000000000000000000000000000011c006ff860000000000000003f200000000000000000000a300000000000000000000000000000000000000000000000000000000000000000000000000000000000001696a408440045ba9cc0000001460053a894200000000000000000000f88000000000000000f48000069005ae0800e30000000258000000007c1a200cb98c0000007bda10700644a6000000000000000000009f802024ca0ab1c200000000000000000000000000000000000000f337d3a00478000000000000000000000000000000000000000000000000000000000000007ad6eb65aad1660000000000000000000000002f80000000000000000000000000000000000019e8a000000000000000000000000000000000000000000000000000000000000000000011ad78000000000000000000000000000034c0000448000000000000000003a0000000000002b003e80000002f600000021a0000000000000000000000000000000000000000000019dcb6431000000000000000000000000000000f94b0000000000000000304f200006cd86000000358c843e3bc4000031c01e488800000000000000044001338f880000000000000000000000000000000081000000000000000000000000000000000000000000000000000000956eb72000000000000000000000000000000000000000000001b28b80000000000000000000000000000000000000000000000001b1cd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a5b00000000f40f0c80c0e1f80c1428,
0x100000000000000b255000000000000000000000000000000000000000027cde000018ac232003b200000000000000000000000000000000000000000000000000000000000030e2d000020cff800034a00000000000000000000005f40000000000000000000000000000000000000000000026915e40000000000000000000000000000000000000000000000000000000000000000000000000026b1b005d000000000000000000000000000000000064fa200d20000000007dc01cf000000000000028866005cc0000bf0000000c4f5c0000000000000000000172000000000000000000b88000000ac25b4000005c00000000000000000000000000000000000000000000000000000025c000000000000051c000000000f7b50000000000000000c40000000008ee359ddbee0000000006a0f400eef7800000000000000000000390000000006a80000000000000000000000000000000000000000000000000cc000034e000077e5a00000000000000000000000000000000000000000000000000000000000037600000000000000025200000000000000000000000000000000000000000000000000000000000036800000000118000000000000000000000000000000000000000000000000000000000000000000036d9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000125ac8000000000000000000000000000000000000000000000000000000000000007b0000000000000000000001f000000000003a1c6000009c000000002c000000004d980000000000000000000de48000000000000000000000000000000000000000000064000000229d8e77100000000000000000000000000000000000000000000000059e700001ea00f40000000000000000000000000000000000000000000000000000000000000000000000000002583c1000e2954a1cce00000000000000000000000002fe0000000000000000000000000000000000000000000fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001017800001e2ef000000000000000000000000000000017c00000032a000000000009c8000000000000000000009d7700001dc007580000005d0000000c5604015faf000017600000000000396ba00005d40000000000000bc8034276b5000000000000000000002d0fe7ebf2ce00000000000000000000000000000000000000002940000002a95200a013c01fc44803f600531fa0ad30034800002d9f11a5e86530b8000000001c90000000000029000a80000000000000000000000000000000000000000000002d375730b98c2a12000000000000000000000000000000000000000000000000000000000063170000000000000000000000000000000000000000000000000000000000000000000049800d793f339600000000000000000000000000000000000000000000000000000000006e2df33000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f9a602f40000000000000000000000000000000000000000000000000000000000004597ebc0000000000000000000000000000000000000000000000000000000000001138780000000000000000000000000000000000000000000000000000000000008700000000000000000000001f6000000000fa800000000000000000000000032ca248000040cc05f581c8e800f990926775da480000000000000c20000000000000000000005d85c33c1dae972000000000000000000000000000000000000000000000000000000000000000160a2442290cbb199b2adb4dbe5362773d6e36679d6ec00000000000000002b9acd86d3533596ca64800000000000016179588423300550a0f3028080000a98741a0900002ac310b068011eab80400350000000000000000009580000000001c000000000000b000000018000000000000400000000000000000000000a902000000000000000000000000000000000008c0000000000000000000000000000000000000000000000800005440000000000000005e80000000000000000000000001240000000000000000000000000000000000000000000008e00005400000000000000430000000004dc0000000008c000053d5a00000000000000029c00000029a0cad56eb8360000000000000001fa000000000000000000006f40000000000000f50013c00004e800000007054d600003a600000004837000000000473e86000000000000000f9f22b0000000000000000000000001be00003a800000002e290000000000000000000000000000000000000000001bc0000121da1c0000000000000000000000000000000000000000000000000000000000000000000048000004a20268000000000000000000000000000000000c00000000000000000000000000000000000000038eb24c0000000000000000000000000000000000000000000000000000000000000000000000000015efb6300000000000000000000000000033c00009780000000000000000073401f800000000000000c200a280000000000000ae000000000000000000000000000000000000000000000000000011aa803448c00000000000000006f428000000000000000000000000007b8000000000000000001c0000050800a0001b895c5d70035a00000008254007b401993fa70ea00000026400ca1a0f052000000000000000000000000062,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4169138176 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4169138176

def c_Sw_m5s3_4169138176 : List ℕ := [0x102a60b04c6220296180280aa00220702d2010b01ff0e51fd08a1fb0890b10f53531897400b944c18873b07544709559718776c01a4780770ad02435109434f09334d07234b06f5c805259c10c35605f4d20064cd00f4c80074bb0032090040af0017f00009db14c00075b7076e61b01a70590711865b60b61ae00d1ab0761ad0921a90ba1a70912fb10b2fd10a2f91092f710846605e1b105071808c70e0b835605f1b300c98704f0002ff05d0700f334f0ec3510ef35318535518434d0e834b0e320618398704f3590f29db14c00035605f05e75b1820004663572ff05e18135410241210720400520706420305f20105e1ff0af1fd0711fb07360a0470b00023511800ad17f7400b975617e44c17d46217c0ab01634f0eb34d0e634b0e15b317b59d17a05c0097690181ae00d0570ff4750f11ad0b51ab0b41a90b31a70b20591055b60e41b10507060b74670113530701b300c05b00898704f4c80074bb0034b71792090040af0017f00009db14c00075a3572ff05e0020ad03d0ab01676c01a7690184780514750545c81065c504b1ac0f71ab14d0b10f53510ee34f0ea34d0e434b17874b17774317673f17573d17445717344f17244b17144917073b07544716f6f716e6ef16d6eb16c6e916b05600905d02c05910546701135307071808c70e0b87060b76e70901af0b605b00898704f4cd00f4c80070af0017f00009db14c00075a5b63572ff0e40020ab0230ad08f77102676202b47d05346e0635cd04a5be08e4d000a4c30220af0017f00009db14c00070f3571ab0b005714d00d1a90621a70525cb0745c905147b02547901a76f08d76d03d0ac0020ab01b77301e47f0495cf0f61b105071a10471808c1b300c98704f4d20064cf0174cd00f0af0017f00009db14c0003572ff1ae1ac1aa0b00570f716a1a800d1a71031b300c98704f0005cf1b01ae1ac1aa0f61693541023f210120400520716820305f20105e1ff0af1fd0711fb0735ea01049b00b2090047f00009db14c00073a44635235034e34c34a0b10f50615c410005c0091ae00d0570ff0590fe1ad0b51ab0b41a90b31a70b21b300c05b00898704f0007075b74754661b00f11672fe01d2f71662fd0fd2fb0fc2f90fb30301c98704f0007243000e90b06180280aa0020ad0fa5fa1654c80074ab0460af0017f00009db14c0002010b00b00f56200360aa0020ad0b16021644d000a4b30480af0017f00009db14c0001ff0b00e50f76220290aa0020ad0f961e1634d20064cf0170af0017f00009db14c0001fd0b008a0f66220290aa0020ad0f861c1624d20064cd00f0af0017f00009db14c0001fb0b008900520303c1fd0f71fb0f61ff0f52010b06130376220296200366180280aa0020ad0247620f475a0703520f33551610b10105eb08a35108934f14f34d14e34b14d3571602070f120502093204f4d20064d000a4c80074c30224bb00349b00b3590f22090040af0017f00009db14c00098704f0020ab0280b105e6190b02000051ff08a1fd0e91fb0e52050203510892070f193204f0ad08b2030214c800749b00b2090040af0017f00009db14c0009875eb08a00520100e20305f1ff0af1fd0711fb07360a0470b00020ab0167690892050200ad0ae3530f034f14f34d14e34b14d93204f2070ef74a0ee4c80074bb0034ab0462090040af0017f00009db14c0009873510890051ff08a20305f20105e1fd0711fb0735ea0100b00020ab02377115f2050203510890ad0603530ed34d14e34b14d93204f2070ec7680eb7420ea4d000a4a304549b00b2090040af0017f00009db14c00098734f14f0051ff08a1fd0e920305f20105e1fb0735ea0100b00020ad0ad74015e2050200ab01b35108935307034b14d93204f2070e87730e77680e675b0724d20064a10ac49b00b2090040af0017f00009db14c00098734d14e0051ff08a1fb0e520305f20105e1fd0715ea0100b00020ad0ad74015d34d0e473f15c2050200ab01b35108935307093204f2070e37730e27680e175b06f4d20064a10ac49b00b2090040af0017f00009db14c00098734b14d15b7ed15a7ef1593f215844615700615605a1557f100b49a15493204f9861530ae1527f31517eb1507e914f7e714e7e514d7e314c0009db14c,
0x101f61e08361c08261203c60a09620200520702d2010b01ff0e51fd08a1fb0890b109305600905908c2ad0300070191b105793303230001d2ff0902fd1222fb1212f91202f711f35605f30301c05b00898704f4d20064d000a4cf0174cd00f4c80074c30224bb0032090040af0017f00009db14c0006e72041aa05c08c0562aa0310090382a506c2a706b2a906a2a306957008715a0731570865760950050942ad03015d01500701993303230001d2ff0902fd1222fb1212f91202f711f30301c98704f0006e742b42942642442141a1580b20c35790c200202700903857009815607315b1ab15d01500701900093257642b4294264244211580040951aa2a20312a71a92a51a86c51a76bb1a62ad0302ab0812a911e93311d6c711c00042642441a15c1580050941a51ae0725b61a45a21a34661a245211b20600520100e1ff0141fd0131fb01220302160a0475f60ce5ea0104bb0034a708549b00b2090047f00009db14c0002041b00b105709300d1ad0681af0a21a90a11a70a05cf09f5d508447f09e48503920600520100e1ff0141fd0131fb01220302162309d62903560a0475ea0100b00750ad1a173a1a044619f35605f1b300c98704f4d80344d20064bb00349b00b2090047f00009db14c0006e72041b01aa05908c1061ac00d1a90621a70521af09c5cb09b5c90775bf0c147b02547901a46f02b76f02f76d02a76303761e08361c08261203c2020050aa00220702d2010b01ff0e51fd08a1fb08935605f1b300c98704f4cf0174cd00f4c30222090040af0017f00009db14c0002041b01aa0b00ac0590750b51ac00d1ab0b41a90b31a70b21b300c98704f0005b71b01ae0720b61ae00d1ad1195b70fe5a711a1b300c98704f0004664561b01aa1a81a60590710816c70cd2aa0310020272a90cc0050790090cb2a70ca2a50c92a30c85760c75740c656b08015807315b19e1570e430107d2ad03015d01500701940b06640309a42003342a02e41b09942503a42803b42703f93302020400520303c6030975fb0c561f02f61d02a6130376220296200366180280aa00220702d2010b01ff0e51fd08a1fb0890b10f573b07575207c45e1144470953530f05ae19d59719c74a07f45611a5a61191ac00d1a70711a90e11ab0e335109434f09334d07234b06f76e02547a07e71a10476c01a47806771808c76202b46e0c470e0b87060b70ad02475a0111af11805800946605e05d0701b10506e709035605f1b300c05b00898704f4d20064d000a4cf0174cd00f4c80074c30224bb0034b30484ab0462090040af0017f00009db14c0002ff05606f11700402700919b55a11655319a0030c35790c200042940a4021570060e40270030c30090380051175790c257009855a11615607315b19915911530107d71a19815d01500701942003340b06642a02e42503a42803b42703f93302020400520303c60309761f02f61d02a6130376220296200366180280aa00220702d2010b01ff0e51fd08a1fb0890b10f53530ed47a1975cb19673b07544709559719576202b75207c74204d46e0c145e11444e06535109434f09334d07234b06f0ad03d5be08e5ae11359e05535605f4d20064d000a4cf0174cd00f4c80074c30224b30482090040af0017f00009db14c00076f76d75b7076e61b01ab0590e303e1550c015307857a07a0020270050730090385700af00042b42642442115c15a15815600607303e1550c015307857a07a0020270090385700af00507315711215b0bf1590be30107b15d01500701942003342a02e42503a42703f93302020400520309661d02a61f02f60b04c6220296180280aa00220702d2010b01ff0e51fd08a1fb0890b10f53531947181937460bd4521924781915c919073b07544709559718f35109434f09334d07234b06f0ad03d5a211135605f4d20064cf0174cd00f4c80074bb0032090040af0017f00009db14c00076f76d75b7076e61b01a90590e118e15403e15310f00057015c15a1581560af18d15403e15311057718c57507900042642415c15a15815600507302700307a00507900903857b07857411057010f15203e15b0bc1590bb15710e15510d30118b41318a15d01500701942003342a02e42503a93302020400520309661d,
0x11ae0f62f90a92f70a82fb0881ab04a1ad04b2fd0a771e06d5ce04971c0405cc0535c405471405805600905d08e2ff05e47b02547901a46f02b46701147e01e47c02647401876f02f76d02a76303775b04c77201b77002376801661e08361c08261203c0aa0022020050ad01f20100e1ff0141fd0131fb01260a0472ad03015d01500701920702d05907535605f30301c05b00898704f4d20064d000a4cf0174cd00f4c80074c30224bb0032090040af0017f00009db14c0009324292041b00b008a08a0570535cd04a1aa07530001d2f90d12fd05d2f705b05d1312fb13071b07e7190675c907770f0c42ff05e47b02547901a46f02b46701147c02676f02f76d02a76303775b04c77002361e08361c08261203c0aa0022020050ad01f20100e1ff0141fd0131fb01220702d60a04735605f30301c98704f4d000a4cf0174cd00f4c30224bb0032090040af0017f00009db14c0002041b00b00590750892fb0442fd0432f90422f705c1b00725b602c1af04198704f00047d4664292fe05d08e08e5bf0c146f02b76303761203c1aa0750aa0022020050ad01f20100e1ff0141fd0131fb01220702d1b105760a04705800935605f05b00898704f4c30224bb0032090040af0017f00009db14c0003012040b005c05608a1c55cd1c41b000d1a90ba1ad0921ab0761a70911af0411b300c98704f00047d4292fe2fc2fa2f82f605d0890b02000051ff0e51fd08a1fb08920702d0b104720309635605f4bb0032090047f00009db14c00060a20404701d2fb0442fd0432ff0502f90422f705c1b009305600905906e7240e930109047d1c345211b4850396210d505d0646290350b002d2060052031c220100e1ff0141fd0131fb01235605f30301c05b00898704f4d80344d000a2090047f00009db14c00093260b5f74293fe20409000d1ad0681af0a21ab0a61a90a11a70a05cf09f5d508405800947f09e48503905709320600520512f20100e1ff0141fd0131fb01220302162309d6210d562903560a0475ea0100b00020ab0230ad12e7710267460bd1b105735605f1b300c05b00898704f4d80344d20064d000a4bb0034a708549b00b2090040af0017f00009db14c00047c4534293fe30105c09002700512d00312c57c12b56b08015808c4211c142d1c041a1bf3fe1be6191bd6251bc6121bb41210700912760a0475f60ce0b00020ab0360ad08b00701962103b5ea0d34d412a4d000a4c80074c30224bb0034a708549b00b0af0017f00009db14c0009324283f320508c0af15b0871570985710d400402700308c15d0150070190009324284204133ff15800808c1ba0080562aa0312a506c2a706b2a906a2a306915a03e1551b91531b82ad03093311d1571295621280004133ff15c15800308c0020ad08b0ab0365ea0d362103b0b112720408c6f71b76e61b64031b571d04e4291b41b105705d0b22fb1266ff12540b1b370e05941a0cb3f21240080900050795781b25740c655a1b15521b05431af2f705b71907b93303271b07d56b08098704f4d000a49b00b0af0017f00009db14c0004264243011590790020ab0230ad08f77102676202b47d04046e0630b10930560090590b35a71ae5cd04a5be08e1aa08c35605f05b00898704f4d000a4c30220af0017f00009db14c00071c70f6f66e72041b005c08c00520703920100e1ff0141fd0131fb01220302162903560a0475ea0100b00020ad06074204d48408444e0655d40a659e0551aa08c05d1ad0ab02377102647d1ac35605f4d80344d000a4bb0034a304549b00b2090040af0017f00009db14c00071c6f66e75cc5a62040590b300d1ad0921a90ba2fd0d22f90d11ab0761a70911b11231af0412ff0701b300c98704f00071a2fa2f605d0090b20cd6c60812aa0312a70ca2a50c92a30c85760c72a90cc0020272ad0300070190009324261590080040900816c70cd2aa0310020272a90cc0050790090cb2a70ca2a50c92a30c85760c75740c656b0801580b24270a542505a41b05971b07471905170f0635ca0d05c80cf5be09c1ae0f642a0a442804e1ad04b4200a35ce04971e06d71c0405c405471405847b02547901a46f02b47e01e47c02647401876f02f76d02a76303777201b7700237680160aa0020ad,
0x104f4d20064bb0030af0017f00009db14c0002f705709002c46701105c06675b0240ac0020ab01b77301e0b10855b707247f06d1b10421af0d91ad13a1ab0d871f0a935605f98704f4d20064bb0030af0017f00009db14c0002f905708b09320508c0001b00b105708513977301e62302e47f06d20404771f0a460b01f42b04835605f4d20064bb0037f00009db14c0003010ad0570481d71a800d1a70525c905171805b2f601d2f906644d0b92fb1267410ad6ff08530104842a02e6221392ff05e77301e47901a46701120404747f04976d03d75b02460b01f5cf0f62fd07c1b105035605f30301c1b300c98704f4d20064cd00f4bb0034a10ac7f00009db14c0001ae1ac1aa0ad05c05706610c59d1d61a600d1a91d56ec1d41b10421b300c98704f00044c2f91ae1ac1aa05c0570661d37690184750587150a36190334210731570e440309a40b06615907942703f61f0f942503a61d0f815b08b6030b15fb0fa42809020404715d01500701960b01f93303235605f4cf0174cd00f4c80074bb0034b30484ab0467f00009db14c00042b3010ad0570481d262103b77102620404747d04060b01f71d04e35605f4d000a4bb0037f00009db14c0004283010ad0570901243f30d35eb08b5431d10080562aa0312a906a2a706b2a506c2a30692ad03093302020404760b01f4bb00349b00b7f00009db14c00015b0ad08b1115a31d01a800d1a71cf4530bd5a11ce6f21cd74712e4511387451cc1af0aa1ad0d76f01372fa01d3011252f91cb2f71ca2ff05e40b06646701120404775b02460b01f6030b135605f30301c1b300c98704f4bb0034b30484a70854a51367f00009db14c0006ff2fc1b01aa0ad05708500d1a90621a70525cb0745c905147b02547901a76f08d76d03d0ac0020ab01676901847505805600905907c1ad1c971a0d27161c87150a76f61320b108c1b10431af13520408e71805d6fe0d635605f1b300c05b00898704f4cf0174cd00f4c80070af0017f00009db14c0002fd1aa05c07c07315b0bf1590be1a800d1a70901570e440b06660309740309a5fb0c575207c74a07f45613445e13330107d42503a42703f42a02e42803b42003361d02a61f02f6220296200366180280aa0020ad03d15d01500701976e02576c01a0b108c93302047a07e47806735605f1b300c98704f4d20064d000a4cf0174cd00f4c80074b30484ab0460af0017f00009db14c00071b7197177146ff6f72051b01ae1ac1aa05907c0562aa0310090382a506c2a706b2a906a2a306957008715a0731591151570e442703f42503a40309a40b06661f02f61d02a5fb0c560309776e02576c01a74a07f75207c47a07e47806745613445e13305800905705842a02e4740184200336220297680166180282ad03015d0150070190aa0020b108c9330200ad0961b104320408e71a0d271805d7150a76fe0d66f613235605f05b00898704f4d20064cf0174cd00f4c80074b30484ab0460af0017f00009db14c0004293002fd1ab05c0b01c75ae11345f07c7531c605600905906544f04d59e05574306035605f05b00898704f4b30484a30457f00009db14c0006ff1ab0ad05c09607315d0150070191590bb15b0bc00093242b4264244213001b01a715609008c42912f3f21016210d59330205ea0104d000a49b00b7f00009db14c0002050b108c03948406e2060050580092030210570936290355ea0100b008e7240fd20100e1ff0141fd0131fb0121b10437150a760a04705b00898704f4d803449b00b2090047f00009db14c0002fd20405c08e0187680164750580aa0020560090ad01f05907560a0471b105035605f05b00898704f4c80074bb0030af0017f00009db14c0007142040b005c08e0502fe01d3010572f705c2f90422fb0442fd04330301c98704f0001b105c05008905c05730001d47c0262fb0442fd0432ff0502f90422f705c7700231b008a0aa0020b10ce5f70900ad01f60a04735605f30301c98704f4d000a4bb0034a70850af0017f00009db14c0009324293fe2040890562aa0310090382a506c2a706b2a906a2a306957008715a0731570865760950050941590794270a542505a41b05971b07471905170f0634200a342a0a45ca0d05c80cf5be09c30001d,
0x10120b007560a0470580091b10501b300c05b00898704f4d80344d200649b00b2090047f00009db14c00070e30120405c05604800d1ad0681af0a21ab0a61a90a11a70a05cf09f5d508447f09e48503920600520302162903562309d5ea01020100e1ff0141fd0131fb0120b007560a04720504976202b46e0c405800905d0481b104005702370e05935605f1b300c05b00898704f4d80344d200649b00b2090047f00009db14c00041b3012fc2fa2f82f60400996130370aa0020ad08f0b108c4c30220af0017f00009db14c00076341b20504900520100e1ff0141fd0131fb01260a04720302120706420508c5ea0100b00020ab0167690184750615c40ab1a800d1ad0921a70910ad02475a01146602c5b70721ab0761af0412ff07035605f1b300c98704f4c80074bb00349b00b2090040af0017f00009db14c0002fc2fa2f82f61b005d0481f115a0af15912b5710d457d12d00402700305142d1f04261ef4241ee5d11ed15704a5ca1ec5c81314801eb4121ea47b02576f02f61e08347901a76d02a61c0827741e95b602c46701120200575b04c20100e1ff0141fd0131fb01242113e60a0475c506120502e4740186220297680160aa00220702d0b104942b1e834d0e734b0e25cf0df47e01e7720483530f434f1e77631e646f13d0ad0405be1e500912315d01500701993303205c05035605f4d412a4d20064cf0174cd00f4c80074bb0032090040af0017f00009db14c00041b3012fc2fa2f82f61b104005615a03e1590802aa0312a91e41551e32a51e21531e12a71e02a31df56a12c6ba1de5741dd6c41dc5761db6c61da2ad03015d01500093242742541b1560080030511280020270050d457009856312900042041315700800604a00520100e1ff0141fd0131fb01260a04720302120706420508c5ea01049b00b2090047f00009db14c00035234e34c34a0b105d04900520100e1ff0141fd0131fb01260a04720302120706420508c5ea0100b00020ab01b4d200649b00b2090040af0017f00009db14c00077235234e0ac05d0481d961209920404760b01f4c30224bb0037f00009db14c00041b0ad04005e2fe01d2fb0662f908b2f709030102330301c98704f0002fc05702606370e05946f13d41a0de5be02605c0501b00230003010570231d846e0dd0005be05d05702608615606957609542a0a442804e4200a371e06d71c04071405847e01e47c02647401800509477201b77002376801641b05915907915d0150aa0020ad04842505170f0934270499330320b108535605f4d20064d000a4c80070af0017f00009db14c0003011b00570230d05cb0741ae0f61ab04a47b02576f02f61e03f20408a5ce0495cc0531ad04b5c405442804e71c04047e01e47c02647401877201b7700237680160aa0020b10850ad04893303271a0a535605f4d20064d000a4cf0174c80070af0017f00009db14c0004273011b00570490cf5c905147901a76d02a61c03a20408a1ae0f642804e1ab04a1ad04b5ce04971c0405cc0535c405447e01e47c02647401877201b7700237680160aa0020b10850ad04893303271805a35605f4d20064d000a4cd00f4c80070af0017f00009db14c0004253011b005705106a2a80312a706b2a506c2a30692ab05600903857008715a0732ad03015d01500701993303215907900042b42942642442141a30115606909c5bf06346f02b76303761209920408a1ae0f642804e1ab04a1ad04b5ce04971c0405cc0535c405447e01e47c02647401877201b7700237680160aa0020b10859330320ad04841a0dc35605f4d20064d000a4c80074c30220af0017f00009db14c00070f3011b00570930f61ab04a1ad04b5ce0495cc0535c405447e01e47c02647401877201b7700237680160aa0020ad02475a01146605e1af1180b10851b105005d07035605f98704f4d20064d000a4c80074bb0030af0017f00009db14c0002ff05705e0661ab0db05d02c46701175b0240ac0020ab0237710260b10855b707247d0401b10441af0aa1ad0d771d08835605f98704f4d000a4bb0030af0017f00009db14c0002fb05706602c46701105c06675b0240ac0020ab01b77301e0b10855b707247f06d1b105c1af0da1ad13c1ab13b71f0a835605f987,
0x10b108c05d02230000c35605f05b00898704f4cd00f0af0017f00009db14c0002051aa00d09557708600509415606941b0402f90d12fb08871c13f71b07d15907942a02e42803b4200332fd05d2f705b15d01542701662202962003661802871907b9330320aa0020b108c30000c0ad00d4d20064d000a4c80070af0017f00009db14c0004242051aa01702547a07e76f02f71a0a561e03f05800905702305d02230000c35605f05b00898704f4cf0177f00009db14c0004272050ab0160711a90621a70525cb09b5c907745707f1b105747b02576f08d47901a76d03d46701175b02474b0ae05800905702305d02230000c35605f05b00898704f4cf0174cd00f4bb0034ab0467f00009db14c0002051aa0ad00d0711a90621a70525cb09b5c90770580090570262fd07c1ab00d1b105047b02547901a46701145707f76f08d76d03d75b02474b0ae0ac0020ab00c0b108c05d02235605f05b00898704f4cf0174cd00f4bb0034ab0460af0017f00009db14c00030020500c0d66ff0962fc02605600905906544f04d74306059e05535605f05b00898704f4a30457f00009db14c0003001ab0ad05c00d13b2f601d2ff06f0570262fd0b02fb0db2f90d81aa00c42803b05d02262003630301c98704f4d000a7f00009db14c0003002050ab00c01d2fb0aa2f90d92f70da1ae00c2ff06f0570262fd07c05d02230301c98704f0003002051aa0ab00c0312ab0812a911e2a714a2a51492a31486c711c69b1476ca14600402700307a00903857b03c5700af15b0bf1590be15711242703f61f02f76e02547a09b5ca0621a800d1a70373fd1f85f51f73fb1457441385f31444501f674204d44e1436f01376ee1422fa01d2f90a92f70a871e1415cf0f61ad04b5c402b2ad03000701947e01e47401815d01593302077201b7680160580092ff06f0570262fd07c1b105042a02e42003305d02262202961802835605f30301c1b300c05b00898704f4d20064cf0174c80074a51364a30457f00009db14c0003002051ae1aa0ab00c03e1550c015307800057b15c15a15815603c1f52aa0312a91f42a714a2a51492a314869b1476ca14600402700307a57b07800903815203e5700af15b0bc1590bb15710e15510d3fb1455f314474204d44e1436ee1422fa01d2f90a92f70a871e1415cf1030580092ff06f0570262fd07c1ab05559f1f31b10502ad03015d01500701947e01e42a02e42003305d02293302077201b62202961802835605f30301c05b00898704f4d20064c80074a30457f00009db14c0003fc3002051a70ab0370d72fa01d2f913a2f713c1ac00d1af1002ff06f0570262fd07c1ab1401a90ab1a70e01b105030301c1b300c98704f0005c447530005c02b0685cf0df1ac00d1ab1401a90ab1a70e05c506147e01e47401877201b7680160aa0020ad02475a01146602c5b70721b11f23010221af0412ff0700b108c35605f1b300c98704f4d20064c80074bb0030af0017f00009db14c00020505d0220240ac00275a0110ab03646602c62103b5b707242913f1b104471d0882fa04041a0dc2fd10a2f91092f710870e0221af0412ff0700b108c35605f98704f4d000a4bb0030af0017f00009db14c00030120505d02200d1ad0681a90ab1a70e05cf0df5c506147e01e47401877201b7680160aa0020ad02475a01146602c5b70721b10221ab07641b0592fb1301af0412ff0700b108c35605f1b300c98704f4d20064c80074bb0030af0017f00009db14c00070e30120505d02213e5c50614740184200337680166180280aa0020ad08f76202b46e0dd5bf0de0b108c35605f4c80074c30220af0017f00009db14c00041a2051b105d02203c61303720200520702d76202b46e0dd5bf0de1b00725b602c46701175b04c0aa0021af0410b104905c04870f0dc2ff06f0ad01f20100e1ff0141fd0131fb01241b04005702360a04735605f4c30224bb0032090040af0017f00009db14c0003012fc2fa2f82f620402d06420600520100e1ff0141fd0131fb01220302160a0475ea01049b00b2090047f00009db14c0002040b105d0490a21ae00d1ab0a61a90a11a70a01ad0685cf09f5d508447f09e62309d4850392060052030216290355ea01020100e1ff0141fd0131fb,
0x10725b60011b10431af13505c08e2fc00020500698704f0000000052030212070396290355ea01048406e0b007505800905d0015b70721b10441af0aa2fa01d2ff06f2f90020570262f70037240e930100720100e1ff0141fd0131fb01260a04720500630301c05b00898704f4d803449b00b2090047f00009db14c0002fc0000052030212070396290355ea01048406e0b007505800905d0015b70721b105c1af0da0570907240e930100720100e1ff0141fd0131fb01260a04720500605b00898704f4d803449b00b2090047f00009db14c0002f70030052030212070396290355ea01048406e0b007505800905d0015b70721b10421af0d97240e930100720100e1ff0141fd0131fb01260a04720500605b00898704f4d803449b00b2090047f00009db14c0002f905600204c0aa00275a0110b104946602c0ad01f60a04720500635605f4bb0030af0017f00009db14c0005b605d00102d2fd1fe2f71fd6f21fc2f914b3fe08971805a42804e2fb08893303242400771c00a20500600030100710b2fa02d2fd1fb2f71fa2f914b71805a42400720500600071c30100a02d2fb0442f90421b00721af0415b602c46701175b04c0aa0020b104905c0090590072fd05d2f705b2ff06f05702371907b0ad01f60a04720500635605f05b00898704f4bb0030af0017f00009db14c0004243010070fc2fa02d2f90fb72506e4850392060052030216290355ea0100b00020ab0072fd05d2f705b0ad01f20100e1ff0141fd0131fb01260a0472050064d80344bb00349b00b2090040af0017f00009db14c00071830105900702d2fd0432fb0442f90422f705c1b00750b10356281f920500698704f4d80347f00009db14c0003010ab05900709557708600509415606915907942a02e42803b4200334270166220296200366180280aa0020ad06074204d41b04044e06515d0152fb0db2f90d859e0550b108c05800905d0222fd05d2f705b71907b05702393303230000c1aa00d42500f35605f05b00898704f4d20064d000a4c80074a30450af0017f00009db14c00020500601a76d02a47806761c03a0aa0020ad06074204d44e06505800971805a05702359e0550b108c05d02230000c1aa00d35605f05b00898704f4cd00f4a30450af0017f00009db14c00042520500f01a47806776d02a71805a61c03a4240170aa0020ad00d058009057023]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4169138176 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4169138176) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4169138176 12 c_Sw_m5s3_4169138176 (by decide +kernel)

theorem lb_m5s3_4169138176 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4169138176 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4169138176 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4169138176

def f_m5s3_4286578688 (x : Fin 5 → Bool) : Bool := (4286578688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4286578688 : List ℕ := [0x1000000000d40000000000000000d38000000000000000000000000000000000000000000000000000000000000000000000000000000000025600000000000b2d92c762b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000001ea007a0000000be002f60000000000000000000000000017d000000000000000000c6000000000002e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f1d8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002540047850908169b49a2009b003801d0034000000000000002e0032800000000000000036400c98000000000000000190032400ac0000000000036200c88000000000000000210032000000000000003d886c31f80000000000001682d001a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001590000000000000000000000000000000000005d0000000000000000000023800000000000000000000deb2c00000000000000000226000000000000000000005a80000000055c0000000036000000000000ab0000051005743e1e090442000b580001c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012823d82be005a00096569cce0ca000000000008bc24000000000000000000000000001f59a4e8036c000000000000000000000000110008b1fc0000e2230945b2e9d05e0000379f27c3228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000000000000000000000000000000000005b3f800000000000008a80356000000386004500384000000000000042000000000000000041c0000000000000000000000000018f2f0000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000373b876a95480077db504552a0000000bfbc74a00000000000bb8000000760000000000000000bb0000000003a800000000000007400000a371385c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ec0000000000000d08000000dd0000000000000000cf8000000000000000000000000ba800000000000009a0b8dc0e090c8101c18,
0x1e40030c009b8009e66000000000c2a3400000000000000060c000000000000000660aedc4f000000000000018400000000000000011a3418d3800004f06c0099124707e9a32000500041156007d802520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b9030000000000000000000000000000000000000022752000000000000000233aa000038a000000000b10000274000000000008600000000000000000042c00000000000000000000000000000c6a40000000004b1820000000016c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036e0000000000000000784c000000000000014f72006980000005f952000000000000000001790000000000000000ee000000000000000000005e80000000000000003ac000000000002700001d38a0000000a600002e80000001be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000344000000000000000001bb000000000000000000d0000000000000000000000000000000000000002f000c58000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026022004c40000a853a9800df87001c100548000000000b2000000000000000000007c0000000000000000000004c000000000000000000007b800000000000000000000460000000000000000000012cb65cc900000000000000620000002aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001660000000015100000000000000000000000000000000de000000000000053400005c0000000000000000a580164cd660000000a78000000880000000000000000000021e00000000000000000000000000000000000000000018ac0af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fbf3660043a190a00828f51c2e391c4e000c48000000000000000c3800000000000000026e663e00000000000c400000000000000002c001b11400000000034a44a4000000000005640202fd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7c621ba40000000000000000000000000000000000000000000000000000000000000b78749800000000000000000000000000000000000000000000000000000000000042a4a00000000000000000000000000000000000000000000000000000000000024e00000000000000000000000000000000000000000000000000000000000027600b30037c3300000000000000019700184c0620000000000000005330000000000000000006db69b2984b25126005f9e4f0773b000000000000000000000000000000000000000000000000003a3e8e5409f50ac08cbe5ec88ce8441aab471e8ec8e432000000000000001cee672b91c771b85bedd82c0e01e6f27854d9f5415802d544492640c03000028616040340000a30ec5234000005401001a80000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000a10280000000f800000000000ae000000000000540000000015a000000000000d800000000030014700000400000504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc00005000000000000000270000000001d40000000008800004fe0c0000000007b000027cd5000027a0ba5002920000000000000000d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400001cc0000000902735000011600000005021000000000cf490da00000000000006775d9600000000000001009b1a800000000000019cd6e54000000000000029e6c8200000018400000b48169000000167000008a6e2f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f55a0000000000000000000000000000000000004a801720000000000000338011b0000000ca000012e00de00000000000000000044800000000000000035e220000000000000001ac0000000000fa280188000000000dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6006d001b5d62bc5830,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4286578688 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4286578688

def c_Sw_m5s3_4286578688 : List ℕ := [0x10090a20181590a215b0ee1570811550541530535620a557104b0080e215d02800093242342141a4164144120e201700303b0050ed5730ec56a0eb1560181550e21530da15d02800702615b0d81590d900093242342141a4164144120080e201700303b0050ea5730a45660e90004234161550080060e201700303b0050e85730a35640e70004234141530080060da1736b21720040170031712aa0362a91702a716f2a516e2a316d57116c2ad03a0070330009324214121590080d90e62aa0362a90e52a70e42a50e32a30e22ad03a00093215b0080d80163010392ff07c3030159870910002fc2fa2f82f61b105c0990362ab0e62a90e52a70e42a50e32a30e215a0181590a21570e11550e01530df5620de00201700516b6d014143116a2ad03a15d0280070339331690090954120dd1b00081af04a1a70641ab0631a90a15d50dc5c502f5b604f1b30079870910004854774754661ac05d0951680aa0030ad02c4bd00b0af0027f00009db13c00075d60d0b009816760a1662060061ff0111fd0101fb00f5ea00e0b01422030472010804bb01f49b00a2090057f00009db13c00061a4662040971651b00081af04a1a70641ab0631a90a15c502f5b604f1b30079870910004754661ac05d0090950163010392fd0382f70a02fb09f2f909e1b00081ab09c1a907e2ff0511af0491a702e5bf0db5bb0627090485b903705800d3030151b300705b00c98709100046e46a4684661ac05c0560930993570da34b0923550d93530d835109734f09534d0933590989db13c0002070b00920993570da34b0923550d93530d835109734f09534d0932060061ff0d11fd0d01fb0ce2030472010803590982090059db13c00061a2040b01421642aa0362a91632a71622a51612a31600006d02ac1410030ab0230ad07f76b02176202547702b46e09d5c70465be09c4ca0044c30140af0027f00009db13c00070f3571ab0b00571400081a907e1a702e5bb09b5b907d46b02246902475f05275d02c0ac0030ab02376b02147702b5c713e1b107c70a0d77080511b30079870914ca0044bf01a4bd00b0af0027f00009db13c0003572ff1ae1ac1aa0b005713f15f1a80081a715e1b30079870910005c71b01ae1ac1aa13e15d3f215c35403220400620705020301e20101d1ff0111fd0101fb00f5ea00e49b00a2090057f00009db13c00073a44635235034e34c34a0b113d0081ad07b1a70611ab0601a905f5b604f05c00d05915b6f615a05704e1af04571502d1b300705b00c9870910004754664562fd2fa2f82f61b00d21590ac0030ab0206190cf5fa1584c80094ab05d0af0027f00009db13c0002010b00cf0d261a0120aa0030ad09a6121574ca0044c30140af0027f00009db13c0001ff0b00d10d161a0120aa0030ad0d65ee1564ca00449f07a0af0027f00009db13c0001fd0b00d00d061a0120aa0030ad0d55ec1554ca00449d0d40af0027f00009db13c0001fb0b00ce0062030d31ff0d21fd0d11fb0d02010cf60b05e61a0126180200aa0030ad04475a1543520993551530b100e5eb14135114034f13f34d13e34b13d3571522070ce20502a9320914ca0044c80094bb01f49b00a3590982090050af0027f00009db13c00098709102a2040062070ce93209120301e20101d1ff0111fd0101fb00f2090059db13c0009875eb14100620301e20101d1ff0111fd0101fb00f5ea00e0b00030ab0277691510ad07974a1502070972050784c80094ab05d49b00a2090050af0027f00009db13c00098735114000620301e20101d1ff0111fd0101fb00f5ea00e0b00030ab02376b14f0ad09674214e2070952050774ca0044a304349b00a2090050af0027f00009db13c00098734f13f00620301e20101d1ff0111fd0101fb00f5ea00e0b00030ab02376b14d0ad09474614c2070932050764ca0044a704d49b00a2090050af0027f00009db13c00098734d13e00620301e20101d1ff0111fd0101fb00f5ea00e0b00030ab02376b14b0ad0cd74414a2070922050754ca0044a507449b00a2090050af0027f00009db13c00098734b13d1497ee1484461477ed14605a1457f100a49a1444140260060299320919861430ae1427f31417eb1407e913f7e713e7e513d7e313c0009db13c,
0x10414160e241b03141504293302a61309a60d03f4c30144bf01a4bd00b7f00009db13c0004234214122050ad0840081b10b31af04a5c502f1a70611a905f1ab06005c0a147401b7680270aa0030ad04475a03046604f2fb0862f90852f70847070ff1ad0a67160fe4130994220133560012040062070922010cf1ff0d11fd0d01fb0ce20303a42003c2fd02d0b10191b30079870914ca0044c80094bb01f2090050af0027f00009db13c00071561b46830105604f0a11a80081ab0631af0491a702e5b61035b903705800d1b10391b300705b00c9870910007064684673011ac05c0560a102246a06775f04070a05760e0414160e241b04c70f05646f09c5bf1990aa0030ad07974a0b241506841309942201393302a45610270904835600120400605800d2070922010cf1ff0d11fd0d01fb0ce05d03520303a0b101942003c2fd02d5b905a5a610105b00c9870914ca0044bf01a4ab05d2090050af0027f00009db13c00071561b4683011ad0560a619870e19741b0316130347620254c30147f00009db13c0005be46f3573012050ab05909c02246a06775f04070a05760e0414160e241b03161303476202546e0db5be09c0aa0030ad0967420b144e0b059e0891aa0081a90a64150681af0491a702e7090485b903705800d1b103905d04f2ff1007070ff7160fe41309942201393302a3560012040062070922010cf1ff0d11fd0d01fb0ce20303a42003c2fd02d0b10191b300705b00c9870914ca0044c30144bf01a4a30432090050af0027f00009db13c00071561b4684663011ac05604f02546e05676303470e04c61203141a0e241704160f0400aa0030ad09475e02274606e35600146a06245208841309993302a20709242003c2fd02d5ba07e5a20fd9870914c30144bf01a4a704d0af0027f00009db13c0007154234143012051a90b00590a60dd1b00081af1965b604f1ab0601a905f1a70612fb0862f90852f70841b30079870910007174664122fe1ac05d04f07b1ac0955b604f05c00d0570990590aa7060ab46703048406b47602147401b75b05e77806a76a0237680270aa0033560010ad06d20709260a05905b00c9870914d80694ca0044c80094bb01f0af0027f00009db13c0004133012fc2050b00990f81ae13e1b10995b70fa2fb0862f90852f70841ab04605d02f1ad0552fd0fc7160ae5c602b5c40650007074774754664130570990299320e20070264220fb42003c41b04c4170574150684130ab30001670f09d70b09b70907d7070fa2ff0af5be0f95ba0875b80495b60f81ae13e1b10992fd02d1ab0462fb0862f90852f708471404e5c602b7160ae05609305d0951ad0364710f776519546d0f676119447305876706c61619361419246f02576303461219161019046b02275f04060e18f46703075b05e60a0d348406b47602147401b77806a76a0237680273560010aa0032070f50ad03f0b101960c03e3030159870914d80694ca0044c80094c703d4c50ad4c30144c10ac4bf01a4bd00b4bb01f0af0027f00009db13c00061b46820303a0362a918e2a718d2a518c2ab18b69418a6b51890020170050e85640e72a30ef3f40e31520181550a61570a741f18841918741d1862ad03a15b0d81590d90090a24230e242003c71418571318470d18371118215d0289330290070264130ab41506841705741b04c3000162ff05170f05670b0677070aa70904805800d2fd06605706505d04f2fb0832f90822f70a95c50555b707b30301505b00c98709100047547247046e46c46a4684661ad0360f32a60a66bf0a80020170050ea2a50f22a30f156e0f05660e92ad03a00703300093242141e4161550080a60ed0040170030a62a71812a51802a317f56e17e56a0eb2ad03a00703300093242141e41a1570080a70a72a80362ab0f46c00a66bf0a800056f42141e2ac2a62a42a20030a60362a90a72ab0f42a70f36c00a66bf0a800201700517d2ad03a0070332a50f22a30f156e0f000093242141e3f61550080e417c2a40362ab17b2a717a6b91796bd1782a90a76c00a600201700517756c1765681755441742ad03a0070332a30ef00093242141c4183f41530080e30a215801815b0ee1570811550541530535620a557104b00042242141215c,
0x109505704e1ad09b70b11315d02893302a46703048406b47602147401b42001c75b05e77806a76a0237680276180200aa0030ad06d60a05941203c1b10381af0452fc0162ff08d2fb0712f90702f706f4220133560012040062070922010cf1ff0d11fd0d01fb0ce0b101920303a3010363030151b300705b00c9870914d80694ca0044c80094c703d4c30144bb01f4a704d4a50742090050af0027f00009db13c00071461b46802a01815708115505415305357104b00042141e15c15a15800905f01815505415305357104b00804f3f91125f11113f70b45ef11074010f73e10e44c10b44a10a15b10c15910d15710941f05b61706c76605847208c5c210859c10759a10642001c15d02861802093302a4c80094c703d4a110549f07a7f00009db13c0004233573002051b01a90ab05904f1035b70631aa0081a90681a702e5b903705800d05d05f7070fc05704e47401b7680270aa0030ad04475a03046603c4220131ad09b1b10381af0453560012040062fc0162070922010cf1ff0d11fd0d01fb0ce2ff08d2fb0712f90702f706f0b101920303a3010363030151b300705b00c9870914ca0044c80094bb01f2090050af0027f00009db13c00071461b46841203c0611a60081a905f1ab0601b30079870910002fa2f82f61b01ae1ac05d05f03505c0665b905a9870910004682fd1ad09b03505c0665b905a1ac03c2fc0162ff08d2fb0712f90702f706f30103630301598709100071461b46846641203c01700303b0050bb5730a454e0ba1540181530861570a70090a541b03141f05b6130343ff0b93fd11b61706c7620255f70b85f511a76605846e09374606e7440b756308547208c46b1194520884501181590b615b1175c21165bb1155a20b55a01141aa0081a702e1a90685b903705800d05d09505704e48406b47602147401b42001c77806a76a0237680276180200aa0030ad03c15d02800703393302a4220131b10381af04570b1133560012040062fc0162070922010cf1ff0d11fd0d01fb0ce2ff08d2fb0712f90702f706f30103620303a0b10193030151b300705b00c9870914d80694ca0044c80094c703d4c30144a704d4a50742090050af0027f00009db13c00071461b4684664121ac03c1a100401700303b5730a354c1a00004233fc1530080060860e11560181550e01530df00056315c15a15808501815505415305357104b00804f41f05b3f91123f70b461706c5f11115ef11076605874010f73e10e42001c15910d15b10c15d02847208c44c10b44a10a15710961802093302a5c210859c10759a1064c80094c703d4a110549f07a7f00009db13c0004234123573002051b01a90ab05906819f54819e00401700303b5730a315201815d0280070331550e400093242342141e3f83f615a15815600804f0d247401b76808a61901c4210844670304130594570b21b103875b04460b06d74b0799870914c80094bb01f4ab05d7f00009db13c0004233572fd2fa2f82f62050ad03c0081af04a1b108b5c502f5b80351a70611a905f1ab06005c0931ad0364710f746d0f647305876719d76519c76119b05704e47401b46f02546b02241504246703076808a76307f75f05260d03f75b0440ac0030ab02061901c4211042fb0712f90702f706f71503c3560012040062070922010cf1ff0d11fd0d01fb0ce20303a0b10191b30079870914ca0044c80094c703d4c50ad4c30144c10ac4bf01a4bd00b4bb01f2090050af0027f00009db13c00061b4683010360391b013e05d02f1ad0551ab0465c40655c602b05604f1af06847602147401b76a0237680270aa0030ad08442003c4130994220133560012040062070922010cf1ff0d11fd0d01fb0ce20303a0b10192fd02d9870914ca0044c80092090050af0027f00009db13c00071561b46830103c09d46f02576303470e04c61203141a0e24150684170855be0f90aa0030ad08441309993302a4220133560012040062070922010cf1ff0d11fd0d01fb0ce70907d20303a42003c05604f0b10192fd0455ba0875b80499870914ca0044c30142090050af0027f00009db13c00071561b4683011af06809b46b02275f04070a05760e0414bf01a7f00009db13c0005bb4173573012050ab05708519a60e,
0x10057f00009db13c0004680b103712d4140c235403275d12c2040063560012070501ff0111fd0101fb00f60c0c15ea00e0b005f4470c005600d0590375b802e20108059708f1a60081ab11d1a912220304761b02a1af0bc1ad0821b300705b00c9870914bd00b49b00a2090057f00009db13c0004682f91b005c02e1211ae0081ad0a91ab11c1a91201a711f1b30079870910002f71b005c03a02176a0723560010ac0032070920b103c3530be35107834f07734d07634b0752040974671285b706347702b5c70461aa03a1ad03644712b1a702e5b907d05600d0590487161b27080516e712a0ab01261b02a05b00c9870914ca0040af0027f00009db13c0004683002ff1b005c0360bf73a13d3560012070505ea00e98709149b00a7f00009db13c00044635235034e34c34a0b103c13d3530be35107834f07734d07634b07573b0bf2040063560012070501ff0111fd0101fb00f5ea00e0b004e20304720108044712b6e712a98709149b00a2090057f00009db13c00061a2ff1b01ac1aa1a605c05703a0a71560181590d91530e31550e40090a241f05b41d1b14191b03f70b43f51af15b1ae42001c61808a6171236151ad41b03161309a6111ac41305960b06d5ef0d65ed0d515d02893302900702641504260d03f0ac0030b113d76901b73b0bf3560012071294761ab4750653530be35107834f07734d07634b07542308e2040974671285b707b0ab0125c61275c50559870914ca0044c80094c703d4c50ad4c30144c10ac4bd00b4bb01f49f07a49d0d40af0027f00009db13c00071761a4463001b01ad05703609f2fa0162ff07c2f70a02f909e3010393030159870910002fc1b105c03302f5c40b347401b42001c7680276180200aa0030ad03f60c04220400620303a41408b5b803505c0393000162fd0382ff07c2f70a02fb09f2f909e1b002a3560012070922010cf1ff0d11fd0d01fb0ce0b10193030159870914ca0044c80094bd00b2090050af0027f00009db13c00061b46802a0162fb0832f90822f70a91ac0082ff0511af0491a702e1a904f7090485b903705805847401b76803c2fd02d71402a30103605d0601ab0334220133560012040062070922010cf1ff0d11fd0d01fb0ce0b101920303a3030151b30079870914ca0042090057f00009db13c00061b4681b002a04f0aa0030ad05275e02246a0625ba07e3560012070929870914bf01a0af0027f00009db13c0004233002051b01a90b005904f0081af04a1a70645c502f47401b76803c4220133560012040061ad05a1a90732070922010cf1ff0d11fd0d01fb0ce20303a1ab0335b80350b10191b30079870914ca0042090057f00009db13c00061b4681b005d0601aa5a11a91a60081a90fd4510b75a31a845306e7470947450cd6f21a76f01a60ac0030ab02376b02147702b5c713e1af0bd2fa0162f70582ff04e2f905f1ad0553560015c406520709205600d3030151b300705b00c9870914ca0044a704d4a50740af0027f00009db13c0004753002fc1b01aa0b005c0580581a556f1a40080da15201815b1a315512615912515712415d02893302900702641f05b41504242201320400630103646902420303e61a07261712375d02c60d03f0ac0030ab02376b02147702b3560015c713e1a60082070922010cf1ff0d11fd0d01fb0ce1af0bc1a91221b30079870914ca0044c703d4bd00b2090050af0027f00009db13c0002f91b01ac1aa0b005c05705f0081af1211a91201a711f1b30079870910002f71b01ac1aa05c05813f3560012070921af0af9870910002ff1ac1aa0b005c05704e08442001c41305961808a60b06d0ac0030ab0274c80094bb01f0af0027f00009db13c0007684232050b003c14005600d05904870e11e7080512fe0162fb1a23560012070922fd02d05d0350b101930103671402a2f911d2f711c5b905c30301505b00c9870914ca0047f00009db13c00061b4681ab0330861520181550ba54f0bb0040171570a700905f41f05b61706c3fd11b7660585f511a0030de47208c41b03161303476202546e09346b1197440b745011856308515b1175c21165bb1155a01140070333ff0b95f70b874606e4520881590b65a20b51aa0081a702e1a904f5b903705800d05d,
0x100661802020303e0aa00360d0980ad02c75c0243560019330292070922010cf1ff0d11fd0d01fb0ce00702646802a1b30079870914ca0044c80094bd00b4a30432090050af0027f00009db13c0004141b01ae1ac0b005901206e7470b84520885f60b95a20b53fe0bb1aa0081a712600401700303b5730a454e0ba42201393302961a0121b30079870914ca0044a704d7f00009db13c0003573002051b01ae1ac1a81550ab0590080060251251a60081ab0b61b30079870910009323001b01ae1ac1a815902208115601815505415b1b81591b757104b5731b600042342115c15200901a0da00904b57005342201342001c20400661a01261802020303e0aa00360d0980ad02c75c0243560010070262070922010cf1ff0d11fd0d01fb0ce46802a9870914ca0044c80094bd00b2090050af0027f00009db13c0004141530b001602246a06775f04070a05760e0414160e241b04c70f05646f09c4130995bf1b52fd02d1a60081ab05c1a90735b813171410442201342001c20400661a01261802020303e0aa00360d0980ad02c75c0249330293560010070262070922010cf1ff0d11fd0d01fb0ce70909046802a1b30079870914ca0044c80094bf01a4bd00b2090050af0027f00009db13c0004143011b01ae1ac0b005901503476202561203146e05670e04c41a0e241704160f04075e02246a06205800d0571334130997090903000162ff0af2fd0452fb0bd2f90bc5ba08742201342001c20400661a01261802020303e0aa00360d0980ad02c75c0249330293560010070262070922010cf1ff0d11fd0d01fb0ce46802a30301505b00c9870914ca0044c80094c30144bf01a4bd00b2090050af0027f00009db13c0004142f61af0b005c01405e75a03060a0594660aa4120e241b03161303476202546e05670e11e41704160f04075e02246a06770a0d770610042201342001c61a0126180202041320aa0033550c80ad02c75c0242fe01693302935600130109000702620709241502e0b10354761b42fd0662fb0832f90825c612770813105800d0570c75b905a2f703a46802a30301505b00c9870914ca0044c80094c30144bf01a4bd00b4bb01f0af0027f00009db13c0001b01ad05c01f13035403242308e76a12f20400635600120712920301e20101d1ff0111fd0101fb00f61b0195ea00e9870914ca00449b00a2090057f00009db13c0004771ad0b103504220400620303e60d09875c0243560012070922010cf1ff0d11fd0d01fb0ce46802a9870912090059db13c0004150b002e1015a71021ac13e5c61b31af0871ab0895bb06259f0b005800d0570ae4570b27170fb47602176a07246b02275f05274b07944f0b174309642308e2040062030471b10393560010ac0032070922010cf1ff0d11fd0d01fb0ce0b10370ab01261b02a30002e05d03505b00c9870914ca0044bf01a4ab05d4a30432090050af0027f00009db13c00046802a08b41504260d03f1b00081ab05c1a90735b80351af0c61ad12e1a708f5960c54470c473b0c30ac0032040063560010ab0122030472070922010cf1ff0d11fd0d01fb0ce61b02a0b10371b30079870914ca0044bd00b49b00a2090050af0027f00009db13c00046805d0350081af0c61a708f1b108b1ad05a1ab05c1a90735960c55b803505c02e4150424470c460d03f73b0c30ac0032040063560010ab0122030472070922010cf1ff0d11fd0d01fb0ce61b02a0b10371b30079870914ca0044bd00b49b00a2090050af0027f00009db13c00046830002e0461aa13e5c602b05609346f02576307f46703075b0441b10381af0451ad0662fc02e47602146b02276a07275f0520ac0033560010ab01220709261b02a0b10379870914ca0044c30144bf01a4bb01f0af0027f00009db13c00046830005c02e13e1ab0465c602b0560931af0bd1ad0832fa0162ff0362f902e47602146f02546b02246703076a07276307f75f05275b0440ac0033560010ab0122070922f703a61b02a0b10371b10333030159870914ca0044c30144bf01a4bb01f0af0027f00009db13c0004683002fc05c02e12d75d12c4140c23540322040063560012070f520301e20101d1ff0111fd0101fb00f60c0c15ea00e9870914bd00b49b00a209,
0x10030ab06a0ad0c377906b73a0c43560012070920b10134850dc4741c74460c55d41c65c505559712e1ac00405c0079870914d806949b00a0af0027f00009db13c00000013e1ab0895c61c559f1c447712f44e0cc76b1307420cb42308e3540323fa0ca20400620301e20101d1ff0111fd0101fb00f61b01935600120713a5f20c95ea00e0b000947502f5c40141b10081af0495b913b05c00746802a9870914ca0044a304349b00a2090057f00009db13c0001ac0040270aa0030ad02c76901b75c02435600120709246802a9870914c80094bd00b0af0027f00009db13c0004740b000901c20400620303e4210b361802060d0982010cf1ff0d11fd0d01fb0ce5c502f47401b7680270aa0030ad02c75c0243560012070920b10084151c35b913b05c00746802a9870914c80094bd00b2090050af0027f00009db13c0001b10080c835403275c02420400635600120301e20101d1ff0111fd0101fb00f20713a5ea00e05c00746802a98709149b00a2090057f00009db13c0004140b10080382fc0331b000798709100005c0070cb3fa0ca3540327430cc20400635600120705044f1394470c059f1c25970c61ae0081ab05c1a90735b80c71a701505600d05913620301e20101d1ff0111fd0101fb00f4750135f20c95ea00e0b002e5c40141ad01f41401246802a1b300705b00c9870914a304349b00a2090057f00009db13c0001b005c0071c159e13944e0cc7420cb3fa0ca3540322040063560012070504470c059708f20301e20101d1ff0111fd0101fb00f5f20c95ea00e9870914a304349b00a2090057f00009db13c0001a70b105701504a1ae0081ab1381a91371a70641b30079870910005c41b01ac0141c04211bf7681be35403220400635600120713561913420301e20101d1ff0111fd0101fb00f5ea00e9870914c800949b00a2090057f00009db13c0004750b10130081af04a1ab1381a91371a70645c513605800d0571337090903001323550c875c0243561bd4751352060062050c260c0c193302920301e20101d1ff0111fd0101fb00f6191345ea00e0b00120070261ad01f46802a1b300705b00c9870914c80094bd00b49b00a2090057f00009db13c0004141b005c01202b5c713e1ab05c5b80c705600d0590124760211af01476a0232f703a0aa0030ad02c75c0243560011ad01f20709246802a05b00c9870914ca0044bd00b0af0027f00009db13c0004141b00b005c0121bc5f31bb3fa1ba7420b100401744e0b000303b59e0891aa0081a71245730ec54a1b915601815902215502515b0d81a904f00901a42201361a01215d02815301630101542001c204]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4286578688 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4286578688) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4286578688 12 c_Sw_m5s3_4286578688 (by decide +kernel)

theorem lb_m5s3_4286578688 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4286578688 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4286578688 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4286578688

def f_2 (x : Fin 5 → Bool) : Bool := (4034920448 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4034920448

def f_3 (x : Fin 5 → Bool) : Bool := (4169138176 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4169138176

def f_1 (x : Fin 6 → Bool) : Bool := (18410864810271965184 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (27 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (23 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (23 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4034920448 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4034920448

def f_6 (x : Fin 5 → Bool) : Bool := (4286578688 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4286578688

def f_4 (x : Fin 6 → Bool) : Bool := (18442390007663558656 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨2, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨2, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (23 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (23 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340281920767580418769689542588941467648 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (52 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (43 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (43 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [6, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99295__k8

theorem PEqualNP.Outside.V_meta_99295__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767580418769689542588941467648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767580418769689542588941467648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99295__k8.upper, PEqualNP.Outside.V_meta_99295__k8.lower_0⟩
