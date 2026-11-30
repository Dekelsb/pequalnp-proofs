import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99547__k8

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

def f_m5s3_4278123520 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4278123520 : List ℕ := [0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000858000000000021e009248e4521900000000000000000000000000000000000000000000000000000000000000000000000000000000000015c000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000001d94600000000000000000000000000000000000000000000000000000000000008600001cc000000000000000000ae0021000000000000000000000013100000000000000000000000000000000000000000000000002a200a38000000000000000000000000000000000000000000000027b30964a4000000000e0790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d50000000000000000002f0009a0000000000000000000000000000000000000000000000000000000000000016c000000000000000000000000000000000000000000000000000000000000000000a400000000000008000000a2002e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe00000840000002dc00000000000ab00000000000001fc00000b56c005a80168000000278000000000000000000009c800004c000000000000000000000000000000000000000000000000000000000000000000000000000000000af8000000258000000000018e00000000000000000000b30000000001280000000018c000000000002480000f91c8802612088401e008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cd8400000000198a600000000000000000000000000000000000000000000000000017000000000000000000000000000000000000000000000059000005a65802280000000d1128dc5cce0000000000000000000000000000000000000000000000000000000000000000000000000000000d400331007e0000000000000000000000001a2654b99226000000001350000000000000000a5000000000000000000000000000000000000000000000000000000000000000000000000ae00000000000000000000296000000000000056c000000000000000001860000519269248a411e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bd69000000080000000000000000000000000000000000000000000168000000000000000000000000000000000000ae800dc0000002aca100000000000000000000000000000000000000000000000000000000000000000160aa00000000000930000133304a8a8000000000009380000009680000000000000000000000000000000000000000000000001505e80000000000001490000000000059c00000000000005d800f863309889e8d0f850080d0701c3809,
0x1000000000000000000000000000000000000000000000000000000005bc00000000000000000000000000000000000000005980001160000000002e2bc00004d00206000044400000000000000000000000000000000000000000000000000000000000000000000000000000000160000026001020000068000000000000000000005880000990040400002800000000000270000000000000000000ac00000000000000000000000000000000000000000000000000000000000000000000000000000015a000000000000000000a680000000000000000056400000000000000000188000000000ba72802200000001f00000000006f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003500000000027cc8aa0000000000000000000000000000000000000000000000000000000000000005ac000000000000000000000000000000000000000000000009f0000000006700000003a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000158000000334ff250000000000000000004f000007200000005f27000000000002500000000012f0000264000000000000000000000000000000000000000000000000000000000000000000000000000054a90be000000000002080000a50000000000000000005a800000000000000000178000000000170000000000014ae400002a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035c000000000000000000ba0000001e800000000000000000000000000000000000000000000000000000000005b8000000000000000000000000000000000000000000000000000000000000000002a000000000000000000001100000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000003b0000000000000000000000000000002e00001e60077001d4009d0000000000000000000015a000000000ef00000000000000000000000000000000000000000000000000000000000000000000000000002b000000000000768000000a7000000000000000000002ae00000000000003ac000062800000000000000074800b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000588000000000000064800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086000009400000000000000009b8d000000000000000000000000000000000000000000000000000000000000000000000000000000086800d200002540000000000000000000000870023e004b0000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c000000000000000000000000000000000000000000000000000000000000000000054c0000000000000000000000000000000000000000000000000000000000000000000b180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007edc400000051400000000000000042a0f098342000009f9de56537a80000000000000000000066f67ba250e85418000000000000000000000000000000000000000000000000000000000000000c87c3d1e0ec7544a1d0a83400000000008f47639198c4540000000000000601f582bf3f204b24128cb8da9c4e9acd8f278a300a0000384608b01818000070078181b00001c6160a828015572004003500000000000000000000000000000000000000000000000000000000000000000001a600000000018000000000000000000000000000000000000b2000000000000000000000000000000000000000001d00000000000000340000000000000000000000000000000000000000000000000000000000000100000000000000290000000001be0b00001bc00004d00000000004c0000374000000000000000000000000000000000000580000371840073000002b00001b62300001b40273801d0710000000000000150780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b0000000000000000000011c2f3d8000000000000000000000000000000000000000000000000000b680000000000000000000000000000000000000000000000000000000000cf0000000381bbf00000000000000189d0000000000000000000000000000000000000000000000000000000000000000000000000000000001f6000034800000009450000000000000000000a77d00000d00000000241b000000000000013b0000000000000114489b8000000000000000000000000000000000000000000000000000000000000000000000000011047000000000000000000b2d3c0000000000000431180000000000000002108b4c000000019710017227548000105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0360000000001947a000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4278123520 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4278123520

def c_Sw_m5s3_4278123520 : List ℕ := [0x10005eb1b01ad0ab05c05113255709d15800d1570760080080051311530950030516a213015509669312f15d0140070099330043f201f2040032a70972070842030122010111ff0101fd00f1fb00e2090029db0d90005eb4074022a92a42a215a05112e00812d55312c15600d15309515509669312b15905815d0149330042040032070842030122010111ff0101fd00f1fb00e2090029db0d90005eb4022a72a42a215a0970132a90752a70a22ab0426b40746aa0554140a140a02060c0736020270aa0060b107062806f43006e00400800912a6d008c2a306a2ad0150070090030519330043f201f2040032070840ad0262030122010111ff0101fd00f1fb00e5650a055b0574d80344bc0194b200749b0012090020af0057f00009db0d90006925eb2a41550960132a909f2a50722ab0562a70416b609e6aa0556a607141602840a02040602c60e0366020275fe0350aa0060b107062806f43006e6d008c0040082ad0150070090030519330043f201f2040032070840ad0262030122010111ff0101fd00f1fb00e00905256706d55b0545570534d80344be01c4b20074ae00a49b0012090020af0057f00009db0d90006925eb2a215309512915400d15305255709d00809400305169312815d01415904015706c0009324074043f32a52a215a09412755412600400815200d15d01400700915904015706c15509c0009324042a515a00800209412555912400806b15200d15d01415905015709b15506a0009324094043f32a315a0931232aa0132a91222a71212a51202a311f0006d02ac08c09a2fc01e2ff11e7080996fa0982fb11d2f911c2f711b5b911a05801b05704f5ab09630301d05b01a98702f00046945b3001ab05c08a0682fe01e2fb1196fe0972f91182f71172fd09a7080995b911605801b0570335af03f30301d05b01a98702f00046945f3001a905c0680932fc01e2fb0952f909470a1152f71145bb1136fa0985ab1122ff0686fe09705801b0570335af03e30301d05b01a98702f00046b45f45b3001a705c0881115b81101ac00c1ab0961af0691a903f1a703e5aa04f5ae03305601b05d08805910f2f710e1b10862fb0956fa10d2ff0682f90946fe10c2fd09370a10b6e610a1b300b05b01a98702f00048546945f45b44643141740b4073f33010861091ae00c1ab1081a71071ad1061a91051b300b98702f0002fe2fc2fa2f82f61b005d0881045d410305c03198702f0004854313011b108601e2ff03d2fd03c3010312fb03b2f903a2f70391b000c1af0671a70665b91021ab0655af1011ad0641a90635ab1004690ff45f0fe45b0fd05801b05708405d0fc60d0fb6030fa5ff0f94460f80b003235608230301d1b300b05b01a98702f4bc0194b20074ae00a7f00009db0d90005eb20708401e2ff03d2fd03c3010312fb03b2f903a2f70391b000c1af0921ad0911ab0901a908f1a708e5960f730301d1b300b98702f00044705c05708408c34b08234d08434f0863510883530f63550f52060f498702f35908a9db0d90003560820032030122010111ff0101fd00f1fb00e5ea0180b00060ad08d76a0f30ab02374f0f235208c3510dd34f0dc34d0db34b0da3570f12070f035508b20500493202f4cb0174ae00a49b00135908a2090020af0057f00009db0d900098702f0032030122010111ff0101fd00f1fb00e5ea0180b00060ab03075d0ef0ad08974a0ee20500493202f2070884bc0194ab02549b0012090020af0057f00009db0d90009873510dd0032030122010111ff0101fd00f1fb00e5ea0180b00060ab02374f0ed0ad0877420ec20500493202f2070864ae00a4a302b49b0012090020af0057f00009db0d900098734f0dc0032030122010111ff0101fd00f1fb00e5ea0180b00060ab0247530eb0ad08573e0ea20500493202f2070844b200749f02a49b0012090020af0057f00009db0d900098734d0db0032030122010111ff0101fd00f1fb00e5ea0180b00060ab02374f0e90ad08373c0e820500493202f2070824ae00a49d02249b0012090020af0057f00009db0d900098734b0da0e77ef0e67ed0e54460e43f80810060e305a0e27f100149a0e193202f9860e00ae0df7f30de7eb0dd7e90dc7e70db7e50da7e30d90009db0d9,
0x10ad02e61a05d4220c72aa0132a90802ad01505d01e1b101d0b10180090162a70582a50402a305057207f5430629330045eb01f3560821b300b05b01a98702f4cb0174bc0194b200749b0010af0057f00009db0d90003f220515900502300c1ad0591ab0ca5ba05b46a02975e0371af0691a903f1a703e5ae03345e0217520243560821b300b98702f4be01c4b20077f00009db0d90001b00ab05703105c4760c976b07a7160c861a05d4220c700400800305e6a70562aa0132a90800090162a70582a50402a305057207f5430621580311550393f90c65f114e74014d4300784080aa30008844c14c3f50c55ed14b6280776000a645a02d74e02359c14a73c0c42ad01500700905d01e46a02945e0214480c340a02040602c9330045eb01f75e0377520246020275fe0355980c23560824d80344cb0174be01c4b20074b00a34ae00a4a10c149d0227f00009db0d90003fa3f22051a70ab05902314900400800708154814800307e00901655b05754306100040b3f83f215503900d15706015304e54201600800800514769a14600305e15b0c06a70412a603115d0140070090009324314094073fa3f43f215815403101600806b54304e15200d15b07d2a203115703915d0140070090009324094073fa3f43f22a61581540310bf2aa0130090162a907c2a50be54307b15a00d1530312ad01515d0140070090009324073f43f22a62a215815615403107600800800304d0050bd55705f54a0bc0004073fa2a615700603905200800800304d0050bb5570535440ba0004073f42a21530060310671ae00c1a70661ab0651ad0641a90635b90ae5af0af5ab0b046804345e02145a02d75c03075202474e0230aa0060ad0b873a05a4460b959701e1b101d0b10183560821b300b98702f4bc0194b20074ae00a49b0010af0057f00009db0d90005ea05d01e0921ae00c1ad0911ab0901a908f1a708e1b300b98702f0005971b001e01e2f70392f903a2fb03b2fd03c2ff03d30103105d0b95971453f303820400320304c20104b1ff04a1fd0491fb04844705a61b02e5fb0475f30465ef0455ed04473b0b80ac0060ab08a2070320b101835608230301d98702f4cb0174ab0254a302b49f02a49d02249b0012090020af0057f00009db0d90005ea1b101d0b15bb0b241602805c03120400330001e46a0292010b71fd0b62030b51ff0b41fb0b32f70392f903a2fb03b2fd03c2ff03d75e03760e03660c0736020275fe03535608230301d98702f4be01c4bc0194b20074ae00a2090027f00009db0d90002061b10ab08a03105d0b230001e5ba0b12ff03d2fd03c2fb03b2f903a2f703946a0294160281b005175e03760e0360aa0060b11442040030ad0262070842030122010111ff0101fd00f1fb00e35608230301d98702f4be01c49b0012090020af0057f00009db0d90005eb35408600c1ad0641a90631ab0651af0671a70665ab0b05af0af5b90ae05c05146804345e02145a02d75c03075202474e0233560821b300b98702f4bc0194b20074ae00a7f00009db0d90005eb1b00ab0511432fe01e2fd1422fb1412f91402f713f1ae00c1ab08a1a70881a90683010864840a944705a73b0a87780a71ad05143007841602840a02040602c3f201f46a02946804345e02145a02d20400362807775e03760e03675c03075202460202774e0235fe0352070842030122010111ff0101fd00f1fb00e35608230301d1b300b98702f4d80344be01c4bc0194b20074ae00a49b0012090027f00009db0d90005eb1b00ab05c05113e15800d15509615305215707600800800513d69313c00305e6c20ad6a70562aa0132a70972a90512a50942a309340513b5fd13a74c1394031384581375fb13615b1355a813442305d61b07a74a0ac76a05c4560ab47607905801b2ad01515d01400700930108605705b43007841602840a0204080aa40602c9330043f201f44705a4840a946a02946804345e02145a02d20400373b0a87780a762807775e03760e03675c0307520246020276000a674e0235fe0352070842030122010111ff0101fd00f1fb00e5c60a55bb0595a60a435608205b01a98702f4d80344cb0174be01c4bc0194b20074b00a34ae00a4ad1334ab02549b0012090027f00009db0d9,
0x100d15906215706015506115304e54217100200800506e6d008c15b0372ad01515d01400700943106f0091703f201f93308b2040032070843540862030122010111ff0101fd00f1fb00e6290705ea0180b00044d803449b0012090027f00009db0d900000000c1ad16f1ab0d85c016e5c80d71af0691a903f1a703e47016d4780d65ae03376416c76c0d545e02161516b61d0d47520d141d16a4250d360302000200800516900901640b03957516856d16754616654306115400d15902315d0140070099330043f30383f71653f90c620400320304c05601b20104b1ff04a1fd0491fb04805d01e1b101d61b02e0590195fb0475f30465f11645ef0455ed0445eb0260ac0060ab01315b01c15700a1530242070323560821b300b05b01a98702f4cc0d24cb0174c41634b20074ab0254a302b4a10c149f02a49d02249b0012090020af0057f00009db0d90000b000407b5420160080379330043f303820400320304c20104b1ff04a1fd0491fb04861b02e5fb0475f30465ef0455ed0445eb0260ac0060ab0132070323560824cb0174ab0254a302b49f02a49d02249b0012090020af0057f00009db0d900015b0b001c0591ac00c1af0d05ba05b5aa04f46a02945a02d1a716275e0ce74e0cf30116160f0285ff02c1a916071815f4170cd40704d1ab0d85c80d74780d676c0d561d0d44250d30020080050bd3fb15e57515d56715c55705f54a0bc0070090090169330043f303820400320304c05601b20104b1ff04a1fd0491fb04805d01e1b101d61b02e0590195fb0475f30465ef0455ed0445eb0260ac0060ab0132070325430603560821b300b05b01a98702f4cc0d24cb0174be01c4ae00a4ab0254a302b49f02a49d02249b0012090020af0057f00009db0d90001570b000a0ca1aa00c1a903f1a703e5ae03345e0217520d160302040b07e1af0d01ad0595aa04f5ba05b45a02d46a02974e0cf75e0ce5ff02c60f02840704d4170cd0020080050bb3f50c556706d55b0545570535440ba0070090090169330043f303820400320304c05601b20104b1ff04a1fd0491fb04805d01e1b101d61b02e0590195fb0475f30465ef0455ed0445eb0260ac0060ab01320703254304e3560821b300b05b01a98702f4cb0174be01c4b20074ae00a4ab0254a302b49f02a49d02249b0012090020af0057f00009db0d90001530b00240cb1ae00c1ad0a41ab15b1a915a1a70c25c70795a70ab59f15959b1585990c347705c4570ac44f15744b1564490c476b08d74b08974308773f08573d0831b101d5eb0263560821b300b98702f4cb0174ab0254a302b49f02a49d02249b0017f00009db0d90000ad05901900d15b07b15706015506115304e5420160080131590233f30385eb0514140a115d01400700941602840a02040602c9330042040032010b71fd0b62030b51ff0b41fb0b31b108a60e03660c0736020275fe0354be01c4bc0194b20074ae00a2090027f00009db0d90002060ab0130132a90752a70a22ab0426b40746aa0552a509c2a306a5650a055b05715400d1570301530310040080030242ad01515d01415b03700093241741540b4071580080060130bf2aa0132a907c2a70c02a50be2a307d2ad01500093215b00803709f2a80132a70412a50726b609e6a60712a306b2ab0422ad0156aa05556706d55b05455705300093241740b4071530080050310562aa0132a506c2a309b2a90756b40745651552a70416a60712ad01555705f0009324154071570080050300132a907c2a307d2ad0159331542a70416a605e2ab0422a50726aa0cc15a00d15705f15505715305455604d55a07e00040b40715c15800302415342305d6c20ad61b02e0ac0060ab02760302040b0cc0020080050236ab0422aa0132a90802a70582a50402a305057207f2ad0150070090b10189330045eb01f0090165430624cb0174b200749b0010af0057f00009db0d90003f22051590231521aa00c1a90683010c81a70231ad0a57170c94680433fb1511af0cb5c707905801b05703175c03045e02175202447705c76b07a69b15054b14f0aa006]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4278123520 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4278123520) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4278123520 12 c_Sw_m5s3_4278123520 (by decide +kernel)

theorem lb_m5s3_4278123520 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4278123520 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4278123520 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4278123520

def f_m5s3_4294901504 (x : Fin 5 → Bool) : Bool := (4294901504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294901504 : List ℕ := [0x10000000000000000000000000000000000009800000000000000000000000000000000006100000000000000009780000000000000005fc9e4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031800000000000000000000371b000d2000023d1c6a00000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001480000000000000002a4c5a88000000000000000000000000000000000000000000000000000000000000004e8000084c220e0000000783b1d154a8008c80000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d800000000000000000000000000000000000000000000000000000000000000000000000240014e00000000000000000000000000000000000000128009f0000000008d0000052000fc000000000000017000ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242009116cc33f42a1106000000194000000000000000000000000000000000000000000000000000000000000000003600000002d0000000000000000000000000000000000280000000001640000000008aa50000000002c00000b32012c4a1e0e87036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009047e3c0000000000000000000000000000000000000000000013b00000000000000000000000000000000009300001a8000000168926bb580000ac800b964b1d8ac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b28021eb588c4156000000000006eb71b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037cf62357ab95a00aec3a1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019600000000000000000142618007000a6ca8dc44a18010e9735a592a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026600624c94c00000000000000000000000000000000000000000000000948000000000000000000000000002ec00000041a0b04248017c885eaf0f2750a01c16220480c3211,
0x10000000008e000000000000000000000000000000000000000000000000000000000000000510000000000000000000000000000008a00000014568d800000320023a00a3348015e00000547ca5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be000055000b70000154000000000006d0000000000000000000000000000000000000000000000000000000025c00000000000000000000000000000000000000608000000000000000004b4000000000003d764927a0000000bea90044c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033400000000000000000000000000000000000000a300000006633d3000004680000003413800940000086b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c0000004c544000000000c90000000000000000000000000000000000000000000000000000000000001280000000000000000000000000000000000009cae80000002840000858010c00004280028758e40000000005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0000000000000000000000000000000000000000000300000000f7000000000000a40000003d8000000000340000001f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278980048df6007abcde2006c80000000000000000000000000000000000000000000000000000000000000000258000000000007a0000000000000000000000000000018000000000000003c80000958000000000000000780005f410000001250000000008100203007fbf9fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c0000005228e000000000000000000000022c00d30000000000023000de6a8000000190006200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab5540000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059131c000001f4000000000000000000000000000000000002180004448000000000000000000fcb0589cce4713814400000000000007c000000000000000000000000000000000000000000000180bc7f402050549000000000a03419eceae56eb558abd4c000000000000027ce26e009b104c489244d59077639d940f94f3e81a65563a056740500800007384c421800001d4060284000004d004007a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001150000000000000000000000000000000000001980000000000000000000000000005400000000000000780000e600000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca0c00001c80000000da00000000000000000000000000000000003e000038c000000000001700001c41600001c204773b5df160000000000000000a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001180000000000000000000000000000000000000000000000000000000000000000053c00000026522000000000000000000000000000570000000563c45c0000318000000238900000000006a4d230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c00005400000000d040000000000d8660000000000000000000000000000000000000000000000000000000013a2c0000000000000000000000000000000000004e09e68000000000000026c4c0000000000e748007c535c0000000000000114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294901504 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294901504

def c_Sw_m5s3_4294901504 : List ℕ := [0x154b1271560081530481550ba15b0865450855470b95630b80004123fa3f63f415c15800507100a20503f20103e2030601ff0841fd0831fb0825eb0b760c0235fa01f0aa0020b10703f21263000132ff1253511246e61230ad03d73a02e35600720706f30301298702a4bc00e4aa00b49b0032090090af0017f00009db0e000074b5964472fc2fa2f82f605907012240312135407c5fb0b520400a20302420101d1ff01c1fd01b1fb01a5ea00d20706f4aa00b49b0032090097f00009db0e000074b3500b107007434b06f34d07034f0713510723530b03550af35707d3590739db0e000020706f1204560b605801805705e4460b205d0b15fb0b55ea00d0b007d5a60b45970221ac09905b01798702a4aa00b49b0037f00009db0e000035720707d11f1aa0211a911e1a711d1af0b35b911c5c511b05801805705e59707a1b105f3000e393309947511a46911948511861911760d1166291154460b220507c05d0b15ea00d0b007d35607434d07034f0713510723530b03550af34b06f1b302005b01798702a4d80794c81144bc00e49b0033590737f00009db0e00002071ac09907a1ae0211ab0ae1a90ad1a70ac1b302098702a0005971b01ac07a0211af07a1ad0221ab0ae1a90ad1a70ac59605e05601805911372409d4301120060991b10ab1b302005b01798702a00093348444705c0990132f70812f90802fb07f2fd07e2ff05d1b011130301298702a0009323543002040e309e20000a20305c1ff0591fd0581fb05760e05660b04c5f302b5ef0265ed0250ac00220707d4be0144bb0114a301e49f01649d0152090090af0017f00009db0e000075e3572040b00aa09e04c0ac00260a02d0b107c4bb0110af0017f00009db0e00004133542050aa0e11101aa0211a910f1a70aa5a60a91af0a41b302098702a0004664574461b01ac0570a910e5a60a905601805907b05d03c5b605b59707a05b01798702a0004664574461af0a410d15800815710c15510b5810a84300a76280a60aa0020b104b00801000510a6950e30031092a30e11530485450a03f40a42ad00515d00400700f0ad0254d807949d0150af0017f00009db0e00009325ed2a420515a0a01082aa0062a91072a71060006952ac2a42a20e30062ab03b2a903a2a703969203800401000302c3f204a5ea00d0b00020ab0e20090a05670375530a55430781520081591051571041551032a30e12ad00515d00400700f3f40a40ad02549d01549b0030af0017f00009db0e00009325ed5452a420515a0a01026a30a32aa0062a90362a70356b60a20040100030a141604940205a2ad00500700f60e0775fa01f4be0144aa00b7f00009db0e00009325665522a42a22050ab0080e20a000809f54404815200815d0041590471570761550750009323f52a315a0e11013000132ff1002fd0ff2fb0fe2f90fd2f70fc30301298702a00072443109d00a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ad03475a0fb0ab03374b0fa3520743550f93510e434f0e334d0e234b0e13570f820709d20500c93202a4bb0114aa00b49b0033590732090090af0017f00009db0e000098702a00a20109e1ff0591fd0581fb05760e0565f302b5ef0265ed0250ac0020b100d5eb0e42030f775f0f60ab04675d0f520500c93202a2070724be0144bc00e4a301e49f01649d01549b0032090090af0017f00009db0e00009873510e400c20400a20709d93202a20101d1ff01c1fd01b1fb01a2090099db0e00009875eb2020e400a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f40ad09c7420f320500c93202a2070714aa00b4a301e49b0032090090af0017f00009db0e000098734f0e300a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f20ad09b73e0f120500c93202a2070704aa00b49f01649b0032090090af0017f00009db0e000098734d0e200a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f00ad09a73c0ef20500c93202a20706f4aa00b49d01549b0032090090af0017f00009db0e000098734b0e10ee7ef0ed7ed0ec4460eb3f20ea05a0e97f100349a0e800609993202a9860e70ae0e67e90e57f30e47eb0e37e70e27e50e17e30e00009db0e0,
0x115d00400700f0ab05593300c4be0144bc00e4a301e49f01649d01549b0030af0017f00009db0e000075e75c73a2050560062ab03b2a903a2a70392a50542a305369203800401000302c5430782ad00515d00400700f3f204a93300c00904b5ea00d49b0037f00009db0e000073a2050b10610062ab03b2a903a2a70392a50542a305369203800401000302c5430782ad00515d00400700f3f204a00904b93300c20400a20302420101d1ff01c1fd01b1fb01a5ea00d0b004820706f49b0032090097f00009db0e00002fc1ad05904804e15a0082aa00615706d1550432a50691530372a90362a70352a306856404d6b40675660666b60650020100050711590724140614160700090273fb06b3f704f3f50443f303f20400a20113e5430782ad00515d00400700f9330644130313000132ff03070702920305c4670191ff0591fd0581fb05760b04c75b0345f302b5ef0265ed0255eb0520ac0020ab01f5fb0482fb0cf2f90ce2f70cd5bb0925b909135600720706f30301298702a4bb0114aa00b4a301e49f01649d01549b0032090090af0017f00009db0e00002fc1ad0b005904802f75e05646b08960f04970b08a35600720706f98702a4be0147f00009db0e00005ba4163012050ad05907002846906375c06270908b60d05135600720706f98702a4bc00e7f00009db0e00005b84143012050ad05906100815909615706a15509515309456209300804815b13d41302d41405160b04560c0230aa0020ad03475a0194660291b105d7060302fe01330107c00307415d00440205a93300c2040736e713c44707074a13b4560b65bf13a5a60b42fb0cf2f90ce2f70cd5bb0925b909159702235600720706f30301298702a4bc00e4bb0110af0017f00009db0e00005fb2fc1ad0b005904809061308f0aa00241b0cc0ad0cb56b0ca5f80c91520084000c81570c71550c66bb0c56a00c42a40481590472ab0416b304200401015d00400700f00307493300c4c20324a906c0af0017f00009db0e000041541240320515a0b00080480062a908e2a708d6b408c2a30755650431540081530485450853f50445ed0a015707d0040100030742ad00515d00400700f15904793300c0004154032aa2a420515a0b00080480612a60062a50882a30472ad0052a90400009322aa15900804701946602975b04570603160a02d0aa0e14120426b20412aa0062a90402a70612a30471580081530485450853f50445ed0a015b0871550ba15707d2a51395470b96971383f707c0040100090273f30be5430782ad00515d00400700f35505093306435600720706f98702a4bb0117f00009db0e00006e63012050b005900207c1372a80062a71362a31352ad0052ab04e0009322a415b0080870402a80061580712ab0413fb06b3f704f6b30425f302b5ef0264130e10ac0020ab0e22a71345670c25530c33f50445ed0a02a30762ad00515d00415b08635505093300c56306a4a301e49f0160af0017f00009db0e00002a42051570b000800507d0bf44a0c073f1336ea0c10aa0020ad0265ee04f35600720706f98702a49f0160af0017f00009db0e00003f73012050b005907c0bd15a0081590871570bc1550bb15307800054315c0780a32aa0062a90400090273f302c2a70612a50882a304754308715800815b1321551311530a56a21301570c35520a12ad00515d00400093240300307404e15a0082aa0062a50691550431570c21530372a90362a70352a30686b406756404d5660666b60650020100090730050711590723fb12f3f512e6ef12d6e912c44f12b44912a74309c3f70c16eb0c044b0bf73f09b73d09a2ad00515d00400700f41408b4130313f30be41608a9330643000132ff03070806370702970a08946802846701946a02f75c06275b03475e09e0ac0020ab02360d03e20000a2030601ff0841fd0831fb08235600720706f30301298702a4bc00e4bb0114a301e49f01649d0152090090af0017f00009db0e00006e65fb5be5ba5b82fc2fa2f82f62040b005907300815b0bd1570bc1550bb1530785420270003f43f215c15800907312956404d0020100050426b20412aa0062a90400090272ad00500700f2a70612a50882a30475430870009324154123fa3f2159072128,
0x102905801805702446e06e46a02f1ad04876209875e0551a901e1a701646701975b04560a02d46802820403675c04635600720706f3030121b302005b01798702a4c20324be0144bc00e4bb0117f00009db0e00004130ab05c0120d42fa0132f91572f71562fd0dd7080635b90d53010312ff03070702905801805702446701975b04560a02d46e06e46a02f46802820403676209875e05575c04635600720706f30301205b01798702a4c20324be0144bc00e4bb0117f00009db0e00004131a90ab05c01e0d22fc0132fb1552f915470a0896f61532f71525bb0d35a70aa3010312ff03070702905801805702446701975b04560a02d46e06e46a02f46802845609720403676209875e05575c04674a03335600720706f30301205b01798702a4c20324be0144bc00e4bb0114aa00b7f00009db0e00004131a70ab05c0160402a80062ab0412a71512a50c42a31501580716b30426a10c800401000307440205a5fa14f4010c93fb06b3f704f3f504474b0974570345f90cb5f302b5ef0265ed0250090275430784130e12ad00515d00400700f3f303f35505093300c5eb0522040360ac00235600720706f98702a4aa00b4a906c4a301e49f01649d01549b0030af0017f00009db0e00000b00aa05c01505f3000132f70812f90802fb07f2fd07e2ff05d1b003430301298702a0004570ad05c0340dc1aa0211a90db1a70da5a50d90580180570a91af0a44550d846701975b0347490d744702e1ad04873b03d35600720706f1b302005b01798702a4bb0114a906c49b0037f00009db0e00004571b00ad05c03404c60a05c0ac0020ab01f5fb0604bb0114aa00b0af0017f00009db0e00002030b00370020ad04c0ab01f60a05c5fb06020200a2010361fd01c1fb01b1ff01d0b100d5eb01a20706f4bb0114aa00b49b0032090090af0017f00009db0e000020405c03601330105f2f70812f90802fb07f2fd07e1b00211af05b2ff0301ab0dc1a90db1a70da5b707b7070295a50d905801805702446e06e76214e46a02f75e09e46802875c06261314d4670194550d875b0347490d70ac0020b100d0ab0235eb01a1ad04860d03e35600720706f3030121b302005b01798702a4c20324bc00e4bb0114a906c49b0030af0017f00009db0e000020420105c03614c56514b15a00815909615706a15509515309456209300803515d00493306441408b41a14a41608a4130317071493000132ff1485b605b1ae0211b10242f91472f71461ab0d61a90d55b80d12fb0d47081451a70d35ba0d02fd0d270a14470e1431ad0483030121b302098702a00046f46b46946605c0570240c52a40062a90362a70356ba0cc6b60a22a309f56b0ca56703715200815706d56404e15b0861590475630b81550432ab0416b304200401000304d2ad00515d00400700f00093241b41741541200803508e2a80062a708d2a50c72a30766b408c1560081531422ad00515d0040009325644152aa15a15815400504e0c62a40062a30752a908e2a708d6b408c5650432ad0050009324152aa15500800504304e2aa0062a506915a0081591412a306815706d15504356404d6b40671530375660662a90362a70356b60652ad00515d00400093241741500800304d01330105f2ff05d30301298702a0002fc2fa2f82f61b105c0240845fa01f0aa0020ad02b5f20594aa00b4a301e0af0017f00009db0e00001ff0b001d0835fa01f0aa0020ad0265ee0584aa00b49f0160af0017f00009db0e00001fd0b001c0825fa01f0aa0020ad0255ec0574aa00b49d0150af0017f00009db0e00001fb0b001b02420200a20101d1ff01c1fd01b1fb01a20706f2090099db0e00005eb20401a00a20302420101d1ff01c1fd01b1fb01a5ea00d0b009e20505673b14044705e0ab05575d02875f02f4690d146b0d00560180590482fd13f5bb0925b909159702235600720706f05b01798702a4be01449b0032090097f00009db0e00001ad05c04804e15a0082aa00615706d1550432a50691530372a90362a70352a306856404d6b40675660666b606500201000507115907241604960e0560090274140513fb06b3f704f3f50443f303f4130e160c0625f302b5ef0265ed0255eb0523550500ac0020b10615430782ad005,
0x107a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030370b100d5eb01a20500c1b10ab93200405c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e000000003f3f20de5eb0521b007a1ad02259603c44702e73b03d0ac0020ab0042040050b101205c00835600720706f98702a49b0030af0017f00009db0e000093200403541a08f41604941300b41405100900461209060e0772040050b101260c0234c20324be0144bc00e7f00009db0e00009320ab00407a1ad02259603c44702e73b0b70aa0020ad0525ea03f3f202754307815d0041b10df2040050b101205c00835600720706f98702a49b0030af0017f00009db0e00009320090040050090df1b007a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030370b101205c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e00009322040050062ab03b2a903a2a70392a50542a305369203800401000302c2ad00500700f3f20de1b007a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030375430780b101215d00405c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e000093220400800505035400b9db0e00004132050b000b0211af0b31b11641ad1631ab1621a91611a71605b915f5a715e5b615d46802845609740205a46701975c04674a0335fa01f75b0450aa0e160a02d05c00835600720706f1b302098702a4bc00e4bb0114aa00b7f00009db0e000041335420500b0062ab03b2a903a2a70392a50542a305369203800401000904b00302c3f204a54307820401a2ad00515d00400700f5ea00d49b0037f00009db0e00009320b10120062ab03b2a903a2a70392a50542a305369203800401000302c3f204a00904b5ea00d0b00155430782ad00515d00400700f93300c2040360ab00849b0037f00009db0e000005c00800815b15c15909615706a1550951530945810a85620934300a70080354130126280a615d00493300c41a08f41604941405120403661209060e07760c0234d80794c20324be0144bc00e7f00009db0e00000ab05c0080dd2fc0137080632fb15b2f915a2f71595b90d61aa0211b11581af05b3010312ff0305b707b707]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294901504 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294901504) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294901504 12 c_Sw_m5s3_4294901504 (by decide +kernel)

theorem lb_m5s3_4294901504 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294901504 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294901504 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294901504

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

def f_2 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4278123520

def f_3 (x : Fin 5 → Bool) : Bool := (4294901504 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294901504

def f_1 (x : Fin 6 → Bool) : Bool := (18446462577257742336 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨1, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨1, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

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

def f_0 (x : Fin 7 → Bool) : Bool := (340282366683253975570093457181935403008 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (34 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [9, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99547__k8

theorem PEqualNP.Outside.V_meta_99547__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457181935403008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457181935403008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99547__k8.upper, PEqualNP.Outside.V_meta_99547__k8.lower_0⟩
