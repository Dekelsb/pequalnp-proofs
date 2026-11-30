import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98868__k8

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

def f_m5s3_4294961856 (x : Fin 5 → Bool) : Bool := (4294961856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294961856 : List ℕ := [0x1682ed58fe00001fa000000000000000000005e00000002e0000000000000000000019e005d00000000016c00008b800000000001f8005c802b40000000000082c12070280800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f68d7286000000000000000000000000000000000000000000000000000000000000000000000000000000000002a234a24046000010c0000000009a000000000000e6700000160000000000000000000008500000000000000000000000000041c00000000000000000000009ecf000006c801ab3f178b84e26128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c5595001f4f9000000000af00000a5000000000000000136948000000000000000000a94cfb00001f0000000000000000000000000000003b00000005200000000000000000000000000000000002b80000000028c00000000094000000000005100000d20c254000000000000000001bede6eb71b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146b1d8a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015900000000093000a40041204000000000007d00000000092802280000000000093800c2af0000100000000000000000000000000000003f800000000000000000002b000000000000001f80000000000000000015a0000310ce682d164b0008ec72371a8c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a23249600000000000000000000000000000000000000000000000000000000000000000000000000000000000a0980cc8e4a000015d0000000000000000005a00001122fad666000000000000000000008800000000000000000000000000043800000000000001a0010f1f61a25101712048360c0500c0e04,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c0000004880000315800000229ac0000000009e7a000000121000022a0000000000091800006a6700000a9280000000000000000000000000000008c7c0000000000000000cdab0000000000000000221ec0000000000000002a15c0000000001c7656d700000001b1400000000006b35c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300000000012200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c800d39b80240002422c0000000021b5f0000001060000000008f0026a003680000b700228002900000000000000000000000000000002171100000000000000000000000000000000000084c3c00000000000b2000006a000000000531ed08000000000ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa00000000000000000000a4994012ba5001e6f10000074009880000f70000000000031c012d000000000000000049004c942f600001de00000000000000000000000007200980000000790000000660000000000000000000007000970000000003c00000208025800000000000770006e0097800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b098cf20055aa800008b000005d000000000004600000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000548000000000000000000000000000000000000000000000000000000000000002a20000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000276d49200000000000000000000000000000000000000226b62f1ba50000000000000000000009c4ea729d4e269322c15884401f0f00000f50000000f40000000000000000000000000000000000bd5f2fd80c16111cd200000029c000029c000000000014c00000000000000e87143214d8c837a110600842c68eb30027d3ca004c01fee73b858320200001cc230581800007484c101d000013001000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0000000000000000000000000000000000000000000000000000000000000000000000000000a980000000000022000000000000a800000000314000000001ca0e00001c8e300000000000000200000389940000000000f00001c20d00001c00576ba9d61a00000000000000013e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248000000000ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00000000025c00003200000004d90c0000000005078000000000000018c0000000000000000003f00000004d19800000000000000000000000000000624ea580000000000000cb000000000000000000180fa9000000000000000b46400000000022740006c420000000000000000006d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294961856 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294961856

def c_Sw_m5s3_4294961856 : List ℕ := [0x12ff0462fd0685a90515a30602ad01215d00700701c1ae00b2fb0a22f90a19330581ab0671a70591ad0a31a90662f70a03030221b300a05b00598707600045945645545344e44a4484463542041b005c0a71120080030050b654f11100302800069e3ff2a81590060e41100040030090b554a10f0003fa2a61570060020b510e54610d00400300905d0003f62a41550060020e306d0080030050345440330003f42a215300600206d00915905f15505d15306d1570b555507100800300510c6a210b00302815d00700701c15b07069f06f0009324054023ff2a92a62a42a20e200915705e15505d15306d54f06c00800300510a69a10900304715d00700701c15b08515906e6a50500009324053ff3fa2a72a42a20e10091550b415306d54f06c00800300510815710769610600304715d00700701c15b0841590836a503f0009324053ff3f62a52a20e01050080030050345500b35440331520090030281550b215d0070070b115b06b1590821570b069f0af0009324013ff3f42a30a81042aa0112a91032a71022a51012a31000006d02ac0a400605907905704f5a607c5a30ae05b0059870760004564531ad05c0a300605706a05907b5a908159e07e05b00598707600045944e1ab05c06700605706a05907a5a908059a07d05b00598707600045944a1a905c06600605704f0590ad5a307f5980ac05b0059870760004534481a705c05900b1a707f1ab07e1a907d1ad07c5a206959f07b59b07a5a70790580060570441af0466f90786f30ab2fe0232fd0a33010ff2fb0a22f90a105d01b2f70a05970571b10fe3030221b300a05b00598707600093345945645344e44a4484460580661ae00b1ad0671ab0591a90581a70571b300a9870760005971b005700b1ad0671ab0591a90581a705759601b05c0060570a86f30fd05904e1af0686f605c1b300a05b0059870760004564534462fd2fa2f82f61b00a300b1af0661ad0671ab0591a90581a705759601b05c0060570440590456f90aa6ee05b1b300a05b00598707600045944e4462fb2f82f61b00a200b1af0661ad0671ab0591a90581a705759601b05c0060570440590436f90a96ea05a1b300a05b00598707600045944a4462f92f61b00a100b1af0661ab0591a90581a705759601b05c0060570a86f30fc0590a76e80fb1ad0a61b300a05b0059870760004534484462f71b00a00a45fb0770ac0020ab0325f70fa4ab0144a600d0af0017f00009db0df0002010b009f0f95fc0420aa0020ad04d5f20a34ac0104a300f0af0017f00009db0df0001ff0b009e0f85fc0420aa0020ad03d5ee0a24ac01049f00e0af0017f00009db0df0001fd0b009d0f75f60320aa0020ad0315ec0a14a600d49d00c0af0017f00009db0df0001fb0b009a01a2030a52010a41ff0a31fd0a21fb0a15f603e5fb0775f304d5ef03d5ed0310ac0020ab04c7470a035201635509f0b10215eb0e33510e234f09a34d0e134b0e035709e20709d2050089320764ab0144a600d4a300f49f00e49d00c49b0043590152090180af0017f00009db0df00098707601a20302e20102d1ff0261fd0251fb0246290190b00020ab04c7470a035201635509f2050083510e234f09a34d0e134b0e035709e20709d9320760ad0414d80134a600d49b0043590152090180af0017f00009db0df0009875eb0e301a20302e20102d1ff0261fd0251fb0246290190b00020ad02774a0f60ab04c7470f520709c2050204d80134ab0144a600d2090180af0017f00009db0df0009873510e201a1ff0261fd0251fb0246290190b00020ab09a2030f42010f374d0f20ad0307420f120709b20501f4d80134ac0104a300f2090180af0017f00009db0df00098734f09a01a20302e20102d1ff0261fd0251fb0246290190b00020ab09a74d0f00ad02f73e0ef20709920501e4d80134ac01049f00e2090180af0017f00009db0df00098734d0e101a20302e20102d1ff0261fd0251fb0246290190b00020ab04c7470ee0ad02c73c0ed20709820501d4d80134a600d49d00c2090180af0017f00009db0df00098734b0e00ec4460eb7ee0ea7ed0e905a0e87f100449a0e73f203c0060979320769860e60ae0e57f30e47eb0e37e90e27e70e17e50e07e30df0009db0df,
0x10281590c76b308e69f06f2a80112ad01215d00700701c9330082ab0532a70502a503f4ba03a49d00c0af0017f00009db0df0006a53ff2a220515a1561540b00080980112a706e2a50831580091530875421416930732ab07215b14015706515508d00400355408500913f43013e62813d0030474040543fe0295fc0425f60325800e50aa0022ad01215d00700701c0ad0419330082a908c2a308b5ea0174d80134ac0104a600d49b0040af0017f00009db0df0006a43f32050b007313c2a60112a513b0006932ac2aa2a82a20730e415800915307369f07215d00700701c9330080003ff2ab2a82a220515a1561540b000807213a20601a20302e20102d1ff0261fd0251fb0246290190b00584d80132090187f00009db0df00020405d08613935401635313835109c34f09b34d09934b0983571372060583590159db0df0002040b00580c31b00570005973f20740232ff0462fd0682fb0a22f90a11ae00b3010741ad0a31ab0671a90662f70a01a705945806445703944f03844b03744904044703674c06374b02774303073f02f73d02c73b0350ac0023560160ab04235502b34f01f35102035302a34d01e34b01d1b10845fd0543030221b300a9870764ac0104ab0144a300f49f00e49d00c49b0043590150af0017f00009db0df0004534042050b005c06813600400300308a0006a455440500800608500b1ad0a31a70594570394490401af0511ab0811a908074b02773d02c5a80610ac0020580060ab0423560160570445fd0541b108435502b34f01f35102035302a34d01e34b01d6f90621b300a05b0059870764ac0104ab01449d00c3590150af0017f00009db0df0004594534043012050b005c0740616f906205800630002305704f2ff0462fd0685a90515a30602fb0a22f90a11ae00b2f70a01ad0a31ab0671a90661a70591b108405d0744540c67480c55f913540113445204845806445703944f03844b03744904044703674603e74c06374b02774303073f02f73d02c73b0350ac0020ab0325fd0545f70294050473ff0280020736a113335601635502b34f01f35102035302a93300834d01e34b01d6a505369f0723030221b300a05b0059870764ac0104ab0144a80c44a600d4a300f49f00e49d00c49b0043590150af0017f00009db0df0002ab2a22051530b00080060730bc3000232f70c12f90c02fb0bf2fd0be2ff0bd3030229870760001b105c0840b654f1323fe0295f60320aa0020ad0315ec0493f40345440330040034a600d49d00c0af0017f00009db0df00069e2a22051530b00080060020730732aa0112a70852a50840090525430862ad0122a90702a306b0009323f215b06d05200807354308615a00915306d1570b51550e31590e400302869f0722aa0112a90e22a70e12a50e02a30a83fe1314031303fb12f3f312e3f712d40012c3f512b40412a3540a705d0742ad01215d00700701c93305845806474c0635fd1294540c67480c55f912845204845703944f03844b03744904044703674603e74b02774303073f02f73d02c73b0350ac0020ab0325f70a520201a20109f1ff09e1fd09d1fb09a3561279870764ac0104ab0144a80c44a600d4a300f49f00e49d00c49b0042090180af0017f00009db0df0002062040b00580112ab0732a90702a70852a50842a306b15a0091550b41590741530b31570e63ff1264051254011240091235a31225a91215a51203f20c31b00572ad01215d00700701c59601b00093245945545344605d07407400200300511f54311e55405f0004043f315900800607400300508900307454e05e5430c20003fe3f31570080060e60b454f0890040030030745430880003fe3f31550080060b411d5500b30040030030745430870004003f31530080060b311c15a00915911b15711a15511915311800058015c0e50232f70c12f90c02fb0bf2fd0be2ff0bd3010bc1b00a730302298707600045945645545344e44a44844635420405c0a705200807354308615a00915306d1550e31570b50030281590e469f0722aa0112a90e22a70e12a50e02a30a84001173f51164031156f41146e90a75a51133fb0bb3fe0ba3f70b93f30b84040626f704e6ef0456f20696eb0436e70b76f806105800630002305704f,
0x19db0df0004462040541581ac00b1a71571af0462fe0232f70ce5ab15659d1556ed0cc2f905a2fb05b2fd05c6eb0436ef0456f704e05800605706a30106245b15444d0cb1ab0671a90664580643fe0295f603e74704845306874f1537410ca74c0631b108405d01b59707445703944f03844b0374470363f301774b02774303073f02f73b0355eb0410ac0020ab0425fd05435601634f01f35102035302a34d01e34b01d35502b3030221b300a05b0059870764af1524ac0104ab0144a600d4a300f4a10c949f00e49b0043590150af0017f00009db0df0004042050b004208754205200800300309000503456304a54403315200915915115715015514f41203b60a09175b09246714e1a600b1ad14d70714c2fc0232f707c2fb0aa2f90a91af0515a806a1ab0671a90661b108405d01b59707415b06d00703c44f03844b0373f50494470363f301715d0072ff07874303073f02f5ed03173b0355eb0419330086f80443030221b300a9870764ba03a4a300f49f00e49d00c49b0047f00009db0df0004593ff3573002050ad05706a0a61ac00b1a714b1b10841b300a9870760002f71ae1aa1a805c07c0cd6f20cf0580060570446f906205b0059870760004594524043ff30105c06214a74203844e0456ee0bb0aa0020ad04d5f20753fa0793f707f0b10215eb09420407c3531493f30b874c1486e70b74040626f80614a300f49b0040af0017f00009db0df0005a85a245944635735034e34c34a30105907914773e03744a0436ea0b90aa0020ad03d5ee05649f00e0af0017f00009db0df0003f73573012050b005907f01a20302e20102d1ff0261fd0251fb0242070d16290195ea0210b00584d801349b0042090187f00009db0df00044635235034e34c34a20407c0ba6f206945204874603e0ac0020ab0325f70293ff0700b102115b06d5eb0949330084a600d49b0040af0017f00009db0df0005a24053fa3f63f23573012050590790736a503f3f20522a405d54308815400915705e15905f15309354f06c55507100807015d0070009324053ff3fa3f620515a0b00700020ab0550ad03160b03b5ec04941304b3f403456304a54403315200915906e6b30d02a60112a50e02ab07215706500400355408500703c3f307300304715506f2a908c2a308b2ad01215d0076a501c4ba03a49d00c0af0017f00009db0df0009324053ff3fa3f620515a0b00080700233010cf2fd05c2fb05b2f70ce2f905a6f30cd6f704e6ef0456ed0cc6eb04305800605706a2ff0465a90511ae00b1ad0701a706f46609275a09160b03b4130900020e32a51465630c83fe0295f603e7470484530681b10841ab0671a906605d01b45806445703944f03844d0cb44b0373f705644904044703674c06374b0277430307410ca73f02f5ef03d73d02c73b0350ac0020ab0425fd05440508535601659707400703c35502b34f01f35102035302a93300834d01e34b01d3f307355508d3030221b300a05b0059870764ba03a4ac0104ab0144a600d4a300f4a10c949f00e49d00c49b0043590150af0017f00009db0df0006a42051550b000806f07905800605708f5b71455a607c05b0059870760004674561ad05c0700ad05800605708f5b71445980ac05b0059870760004674481a705c06f0ae1ac00b1a707f1af0601b300a9870760005a31b01aa1a80280020ab0550ad03d60b03b5ee05641304b3f60e30040030030286b308e69f06f2a80112a30b200701c5630c815409815709915b06b2ad0129330082ab0532a70502a503f4ba03a49f00e0af0017f00009db0df0006a53ff2050b000801c0702a80112a306b2ab0532a70502a503f2ad0120009326a515b06b0b53fb0755f304d0ac0020ab05560b03b41304b0040030030286b308e69f06f2a80112a30b05631432ad01200701c2ab0532a70502a503f9330084ba03a4a300f0af0017f00009db0df0006a53ff2051570b00080991426b204b41203b60a0550aa0020ad0315ec0493f403400400300302869f0af56304a5440331520091590822a209815d00700701c9330084ba03a49d00c0af0017f00009db0df0006a53ff20515a1561540b00080980020ab0550ad03160b03b5ec04941304b3f403456304a544033004003152009003,
0x144605405d0866290190b00581b300a05b0059870764d80132090187f00009db0df0002040040d30b00424050010002050090020091570c215508815b06d54205215905f15309315d0079330083f30175550712040445eb01000800100040500108a0020e355508d15400915302341203b60a09175b09246708f5b70221af0605a204f1a70591ad0a30560061b108405d01b4570393f70564490403f504944703674b02705900f5ef03d73d02c5ed03173b03515901135601635502b0ac0022ab0532a70502a503f59707400703c34d01e34f01f35102035302a45203e34b01d0b10210ab00d6a402915701c15d00715b06d9330083f30172040445eb01005b0059870764ba03a4ab01449f00e49d00c49b0043590150af0017f00009db0df0004050080010893ff01c00400300308a55506554e05e00703c3f30170b10216a40292040445eb01049b0047f00009db0df00040515700801c0900020030050340070b156304a5440330009324133f41530080231621aa00b1a91611b300a9870760005b71b01ae1ac1a60220462fe0231ae00b1ab07e2fb05b1a907d2f905a30116059f07b6ef04559b07a6eb0436f915f44f03844b0372fd05c2f70a045902874303073f02f6f704e1a70591ad0a31b108405d01b45703944904044703635601659707435502b34d01e34f01f35102035302a45203e34b01d3f30170b10212040445eb01074b02773d02c73b0353030221b300a9870764ab0144a300f49f00e49d00c49b0043590157f00009db0df0004050ad05900f0795a90513000232fb05b2f905a2fd05c6ef0456eb0436f704e05800605704f5a30601ae00b1a90661ab0672ff0282f70a01a70591ad0a31b108405d01b44f03844b03745703944904044703635601659707435502b3f30170b102134d01e34f01f35102035302a45203e34b01d5eb01020404474b02774303073f02f73d02c73b0353030221b300a05b0059870764ab0144a300f49f00e49d00c49b0043590157f00009db0df0004594050ad0280112a90c72a30822ad0120009322aa2a62a415900801115e40315d55215c5fb07715800915303354503400400300304715706555408515506f3f50495ed03115b06d00703c0ac00215d0073f30170b10219330080ab00d5eb0102040444ab01449d00c49b0040af0017f00009db0df0006a440500802904b56304a1520091590836b315b2a40112ab0722a908c2a308b2a704100400315706500304755408515506f6a501c3fe02941203b60a0555f603215b06d00703c2ad01215d0073f30170b10219330085eb0102040444ba03a4a600d49b0047f00009db0df0004050ab00800d06e15800915304a56204b6b30d015b06d15d0073f30179330085eb0102040440004134052a715615400504106c54e05e15600915505d15b06b15905f15309355507100801c2a503f6a40733fe0295f60320aa0020b10965fc0950ad0413f209415d0079330082040444ac0104a600d49b0040af0017f00009db0df0005eb40501000b1af0de1ad0dd1ab0dc1a90db1a70da5d50d90580064850d80570d720601a59705720302e20102d1ff0261fd0251fb0241b108462901944605405d0860b00581b300a05b0059870764d80132090187f00009db0df0004052040440753fa0705f304d3fe0295f603e15b06d3f70563f30175ef03d5eb0410ac0020ab04c74704835601635502b0b109634f01f35102035302a9330085fc09534d01e34b01d4ac0104a600d4a300f49f00e49b0043590150af0017f00009db0df00045240520503e07015b06d3fe0293fb0753f70563f30175f603e5f304d5ef03d5eb0410ac0020ab04c7470484530695a30281ab0811a908035601635502b0b10965fc0954040625a806134f01f35102035302a93300834d01e34b01d20405444715a0580060570446f90786f30ab6e71595970571b108405b0059870764ac0104a600d4a300f49f00e49b0043590150af0017f00009db0df0004592ff05c0280030030d60050d56d00a45800e54310d42ad01215d0070090d36290199330080b00420070d24d80137f00009db0df0004594042050620d120601a20302e20102d1ff0261fd0251fb0246290195ea0210b00584d801349b0042090187f0000,
0x10030030d60050d54310d46290190b00420090022040046d00a45800e52ad01215d0079330970070d24050014d80137f00009db0df00000000b1af0de1ad0dd1ab0dc1a90db1a70da5d50d90580060570d74850d859705720601a1b108420302e20102d1ff0261fd0251fb024]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294961856 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294961856) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294961856 12 c_Sw_m5s3_4294961856 (by decide +kernel)

theorem lb_m5s3_4294961856 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294961856 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294961856 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294961856

def f_m5s3_4294965952 (x : Fin 5 → Bool) : Bool := (4294965952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294965952 : List ℕ := [0x1672189e7d0000000000000000000000000005c00000007a00000000000000000000000005b8000000003c800008b00000000000000008ab4000000000000007ebf1f6fa7c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037310ac55618000106000000000000000000000010e68000000000000000000000000000818000000000000000000000000003fc00000000000000000000009cce0000000002a48f1f8f87a3c1d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a00002440000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c400000000000000000000000000000000000000000000000a6000000000a6000002f93801e0ef000000000000000000000000000000000000930000000000029600000794ef100001dc000000000000000000000000000002200000005280000000000000000000000000000000001d000000000290000000000da0000000000051800014a46d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b3fb1d880000000000000000000000000000000000000000000000000000000000000000000005727c0000000000000000000000000000000000000091000d4973214d2c0000000007f0000000009180222000000000006080090422d968640000000000000000000000000000031800000000000000000000000000000000000148000000000000000000ee0000309ecad3e17c98008ec72371a8c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eb2800000000000000000000000000000000000000000000000000050530000000000000000000000000000009d2d58cc500000000000000000000000000058000010f59aca64000000000000000000008680000000000000000000000000042c000000000000084801108a6022494090e07c540b0c00c0a15,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e0000350014f00002800000000000000000000000000000000000000000000000000000000000000000000000000000001960000000000000000000000000000000000000000230000024802a000268cc000000001588000000012000002280000000000045800005066a50004e23800000000000000000000000000000f6620000000000000000000000000000000000003d14400000000000000044cf00000000001a70b462400000029c90000000000a9d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320000000002840000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000004200000998023e00330000000000020e000000000fe0000000008f00000005880000b6002fc0034000000000000000000000000000000020b0e000000000000000000000000000000000000814300000000000000000021400000000035714ec000000000d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093000000000000000000000000000000000000000000000000000000000000000000a0013100001d6e9000006e009800000ed000000000004a4012a00000000000000001d004b140ec00001ce00000000000000000000000006c00970000000750000000000000000000000000000008600978000000003a000002b8025600000000000730004e009680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214b200553cc00008b80000f5000000000004600000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bd5900000000000000000000000000000000000000000000000000000000000015dac000000000000000000000015f000000000b00000161000000000000000000ab80000000000000000000000000000000000000000000000000000000000009bd464200000000000000000000ad8000000000000000882d108679280000000000000000000269359b271369a4c848220f070341800000000000000000000000000000000000000000000000002f972ba5daf17a7e30980bc5dad2ad52a86a9e4ecd23a8000000000000000359a5068232cf209005780202ae66204a89e4ea7c10f87bb74e6071480800006e06c140400001be200b050000070004002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003900000000000000000000000000000000000000000000000000000037800000000000000000000000050800000000000260000000000015800000000490000000001b60600001b4d9000000000000002e0000360000000000001900001ae2100001ac1071b91ca3000000000000000008e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292000050c0000001c9920000000000000000000000000000000000000000000000000000000000000000000248000000002aa000000000000000000000000000000028800000052000001c0000000209180000000005800000000000000025000000000000a3800002500000002317000000000000000000000000000000622da30000000000000000000000000000000000200928a000000000000011497560000000746f0004c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294965952 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294965952

def c_Sw_m5s3_4294965952 : List ℕ := [0x16f204f6ef07a6eb0796f804805800430001b0570462ff07d5a90695a30472fd0a32ad01f15d0150070131ae00a2fb0a22f90a193305e1a90a41ad0ac1a707b1ab0a52f70a030301a1b300905b00398707200045945645545344e44a4484463542041b005c0ab10f0080140050b554f10e00303300069e3ff2a81590060da10d0040140090b354a10c0003fa2a61570060020b310b00401400908354610a0003f62a41550060020831090040140090665441080003f42a21530060020661075540b41580171570b31530661550830080140051066a210500303315d01500701315b06869f0670009324054023ff2a92a62a42a20d90b054e0b215601715306615508300801400510415910369a10200306515d01500701315b0826a50550009324053ff3fa2a72a42a20b00171550b115306654f0b00080140051011571001590ff6960fe00306515d01500701315b0816a50540009324053ff3f62a52a20d80fd0080535500af15201715508015d01515b0641590ae1570ad0009324013ff3f42a30d70fc2aa01e2a90fb2a70fa2a50f92a30f80006d02ac0d600405907f0570465a607e5a304105b0039870720004564531ad05c0ac0040570320590615a906359e06205b00398707200045944e1ab05c0a50040570320590505a905259a05105b00398707200045944a1a905c0a40040570460590775a303159807605b0039870720004534481a705c07b00a1a90511ab0621ad0411a703159b05059f0615a204f05800405704d1af07d6f304e2fe01b3010f72fd0a32fb0a22f90a105d0192f70a059704b1b10f630301a1b300905b00398707200093345945645344e44a44844605e0f51ae00a1ad0ac1ab07b1a905e1a704b1b30099870720005971b004b00a1ad0ac1ab07b1a905e1a704b59601905c0040590ab6f60f405704d1af0606f307c1b300905b0039870720004564534462fd2fa2f82f61b00a300a1ab07b1a905e1a704b59601905c00405907a6ee0f305704c1af05f1ad0aa6f90a91b300905b00398707200045944e4462fb2f82f61b00a200a1a905e1a704b59601905c00405704c6f90f20590796ea0f11af05d1ad0a81ab0781b300905b00398707200045944a4462f92f61b00a100405704605907705d0195a303159807659704b1a600a1af05c1ad0a71ab0751a90741b300905b0039870720004534484462f71b00a00a15fe0a50ac0020ab02d5f70f04af0a04a60050af0017f00009db0d50002010b009f0ef5fc0450aa0020ad02c5f20a44ac0124a30160af0017f00009db0d50001ff0b009e0ee5fc0450aa0020ad0235ee0a34ac01249f0180af0017f00009db0d50001fd0b009d0ed5f602d0aa0020ad04a5ec0a24a600549d0200af0017f00009db0d50001fb0b009c0292030a62010a51ff0a41fd0a31fb0a25f60245ff0a15f302c5ef0235ed04a0ac0020ab02274709f35200835509e0b10735eb0da3510d934f0d834d0d734b0d635709d20709c2050079320724af0a04a60054a301649f01849d02049b00f3590062090280af0017f00009db0d500098707202920303e20103d1ff03c1fd03b1fb03a62902f0b00020ab02274709f35200835509e2050073510d934f0d834d0d734b0d635709d20709c9320720ad05b4d80214a600549b00f3590062090280af0017f00009db0d50009875eb0da02920303e20103d1ff03c1fd03b1fb03a62902f0b00020ad02b74a0ec0ab0227470eb20709b20500e4d80214ab02a4a60052090280af0017f00009db0d50009873510d902920303e20103d1ff03c1fd03b1fb03a62902f0b00020ab04074d0ea0ad0307420e920709a20500d4d80214ac0124a30162090280af0017f00009db0d500098734f0d802920303e20103d1ff03c1fd03b1fb03a62902f0b00020ab04074d0e80ad03f73e0e720709920500c4d80214ac01249f0182090280af0017f00009db0d500098734d0d702920303e20103d1ff03c1fd03b1fb03a62902f0b00020ab0227470e60ad04473c0e520709820500b4d80214a600549d0202090280af0017f00009db0d500098734b0d60e47ed0e37ef0e23f20e14460e00060df05a0de7f100f49a0dd9320729860dc0ae0db7f30da7eb0d97e90d87e70d77e50d67e30d50009db0d5,
0x10580040570ca5af13d59807605b00398707200045f4481a705c0540c860b0904130c70aa0020ad0235ee0393f60830040140030336b30c669f0672a801e2a30805630c915406b15709915b0642ab06d2a70552a50542ad01f0070139330074ba03849f0180af0017f00009db0d50006a53ff2050b00080330682a801e2a30642ad01f2ab06d2a70552a50540009326a515b0640b33fb0435f302c0ac0020ab0c860b0904130c70040140030336b30c669f0672a801e2a30ad56313c2ad01f0070132ab06d2a70552a50549330074ba0384a30160af0017f00009db0d50006a53ff2051570b00080990ae1580171530532a206b15d0159330070006a53ff20515a1561540b000806b06b15201715913b00303369f0672a801e2ad01f15d0150070139330072ab06d2a70552a50540006a53ff2a220515a1561540b000806b01715908915304954213a6930992ab08615b1390040140030651570c51550c455408700908f43008e40402e3fe01d62808d5fc0455f602d5800db0aa0022ad01f15d0150070130ad05b9330072a90c32a30c25ea08c4d80214ac0124a600549b00f0af0017f00009db0d50006a43f32050b00651382a601e2a51370006932ac2aa2a82a20990da15801715306b00303369f08615d0150070139330070003ff2ab2a82a220515a1561540b000808613620602920303e20103d1ff03c1fd03b1fb03a62902f0b005e4d80212090287f00009db0d500020405d09813535200835109b35513434f09a34d09934b09835713320605e3590069db0d50002040b005e0c11b004b0005973f208201b2ff07d2fd0602fb0a22f90a11ae00a3010821ad0ac1ab0a51a90a42f70a01a707b45802745703644f03544b04244905644702674c03774b02b74303073f03f73d04473b0250ac0023560080ab0451b108135501134b00b34d00c34f00d35100e3530105fd02e30301a1b30099870724ac0124ab02a4a301649f01849d02049b00f3590060af0017f00009db0d50004534042050b005c07d1320040140030650006a455440500800608700a1ad0ac1a707b4570364490561af0691ab0631a905274b02b73d0445a80480ac0020580040ab04535600805704c5fd02e1b108135501134b00b34d00c34f00d35100e3530106f90841b300905b0039870724ac0124ab02a49d0203590060af0017f00009db0d50004594534043012050b005c0820bd30001b2f70bc2f90bb2fb0ba2fd0b92ff0b830301a9870720001b105c0810b554f1313fe01d5f602d0aa0020ad04a5ec06c3f40660040144a600549d0200af0017f00009db0d500069e2a22051530b000800600206b06a2aa01e2a70822a50810090345430872ad01f2a90682a30640009323f215b06a03400806a54308715a0171550831530661570b31590da00303369f0862aa01e2a90d92a70b02a50d82a30d740413040312f3f712e3fb12d3f312c3fe12b3f512a4001293540ab05d06b4541282ad01f15d01500701393305e74812745802774c0375fd1265f912545201c45703644f03544b04244905644702674602474b02b74303073f03f73d04473b0250ac0020ab02d5f70a620202920109f1ff09e1fd09d1fb09c3561249870724ac0124ab02a4a81234a60054a301649f01849d02049b00f2090280af0017f00009db0d50002062040b005e01e2ab06a2a90682a70822a50812a306415a0171530af40112215906b1550b11570b24051210091205a511f3f20c13ff0c01b004b2ad01f15d0150070135a908b5960195a308a00093245945545344605d06b11e00401400306b5540b45430890004043f315900800606b0be54e0b200401400306b5430bf0003fe3f31570080060b20b154f0be00401400306b5430880003fe3f31550080060b111d5500af00401400306b5430490004003f31530080060af11c15a01715911b15711a15511915311800058015c0db01b3010bd2f70bc2f90bb2fb0ba2fd0b92ff0b81b00ab30301a98707200045945645545344e44a44844635420405c0ab03400806a54308715a0171550831530661570b31590da00303369f0862aa01e2a90d92a70b02a50d82a30d74001174031163f51153f31146f41136f70ab6e91126e71115a51103fe0853fb0b73f70b6404084,
0x134f00d35100e3530102040284a60053590060af0017f00009db0d500030102900a1ab0621a905159f06159b05044f03544b04274303073f03f0ac0020ab02d5f701d3ff0451b108140407d05d0194520934470d03fb0673f70640580296e70cf1af0471ad0411a703159708215b06a3f30213560083550110b101493300734b00b34d00c34f00d35100e3530102040281b30099870724a60054a301649f0183590060af0017f00009db0d50005a330102d0856f204d45201c7460245f701d3ff04540402e5fc03774d02745903305600405d01944f0353fb04344b0423f70394470267430305f302c73f03f5ef02373b0250ac0020ab02f1af0471ad0411a70315a202959708215b06a3f30213560083550110b101493300734b00b34d00c34f00d35100e35301020402805b0039870724ac0124a60054a301649f01849b00f3590060af0017f00009db0d50003010580290040570320590505a905259a0511a800a1b10811ab0a51b300905b00398707200045944e44a1ae1ac1a605c03300a1ab0631a90525a80320560041b108105d08a45802745201c1af0471ad0411a703174c0407460223560083550110b101434b00b34d00c34f00d35100e3530102040281b300905b0039870724ac0124a60053590067f00009db0d50005a30ab05802f0c01b000a1af0941ad0961a70955b70ce5a908b4660574580273fe01d75a07174c0405f602d0aa0020ad02573a02644601905c0040570291ab05a1a90595970823f30213560083550110b101434b00b34d00c34f00d35100e3530102040281b300905b0039870724ba0384ac0124a600549b00f3590060af0017f00009db0d50005a23010580290846f804c45802774c0375fd02e4050453fe01d3fb0433f70395f60245f302c5ef0230ac0020ab02274701c45304615b06a3f30213560083550110b101493300734b00b34d00c34f00d35100e3530102040284ac0124a60054a301649f0183590060af0017f00009db0d50005a230105702908f43008e00803362808d3fe01d5f602d0aa0020ad05b5ea08c6a40650b10145800db15d0159330072040284d80214a600549b00f0af0017f00009db0d50003f302101400315300515243115100915062902f6d00d65800db2ad01f15d0150070139330072040284d80217f00009db0d50000b101400a1ad0961a70955a914f1af0945b714e1ab05a1a90595a309305800405714d46714c45914b45314a44614920602920303e20103d1ff03c1fd03b1fb03a60b1485fd1475f71465ea07359704b62902f0b005e1b108105d0981b300905b0039870724d80214ba0384ac0124a600549b00f2090287f00009db0d500020402807a44f0357431456ee0b70aa0020ad02c5f20434a30160af0017f00009db0d50003fb3573012050b005906707944b04273f1446ea0b60aa0020ad0235ee03949f0180af0017f00009db0d50003f73573012050b005906402474701c0ac00245304f0ab02d6f30855f701d3ff0450b10735eb14315b06a9330074a600549b00f0af0017f00009db0d50005a24053fa3f63f23573012050590550891580171570bf1550881530495420343f308c5eb05b0ac0020ab08d62908e43108f0080455800db15d0154d802149b00f0af0017f00009db0d50009324053ff3fa3f620515a0b00450862aa01e2a70b02a50d81570c51550452a90c32a30c25540872ad01f0070136a50330009324053ff3fa3f620515a0b000804501b2ff0583010cd6f80486f30cc0580040570322fd0602fb05f2f905d2f705c5a90691ae00a1ad05546605775a14260b0904131411a90a41a705445e09275209160307040b06f0020833fe01d5f602474701c45307d1b10811ab0a505d01945802745703644f03544b0423f703944905644702674c03774b02b74303073f03f5ef02373d04473b0250ac0020ab0455630c955b1405fd02e4050875550c43560082a50cb00701359708235501193300734b00b34d00c34f00d35100e3530103f306530301a1b300905b0039870724ba0384b206e4ac0124ab02a4a60054a301649f01849d02049b00f3590060af0017f00009db0d50006a42051550b000804513f5b713e05600405907f5a607e05b0039870720004674561ad05c055077,
0x10110b101434b00b34d00c34f00d35100e3530102040284a600549b00f3590060af0017f00009db0d500000001b2ff04e2fd0a36f204d45201c7460245f701d0560043ff04505906145703640402e44f0353fb0433f703974b02b5fc0377430305f302c5ef02344702673b0250ac0020ab0402fb0d42f90782f707559e06274d0271aa00a4590151a90131b10811af0471ad0411a70315a202d30102915b06a3f30213560083550110b101493300734b00b34d00c34f00d35100e35301020402830301a1b300905b0039870724ac0124ab02a4a60054a301649f01849b00f3590060af0017f00009db0d500005c0030d27060d32fc01b2ff0584660576f804875a0710580040570320aa0020ad03074203544e0a55b71625a90632fb0d42f90782f70751aa00a1a90131b10811af0471ad0411a70315a202d3010293560083550110b101434b00b34d00c34f00d35100e35301020402830301a1b300905b0039870724ba0384a30163590060af0017f00009db0d500045905c0150a345703644702674b02b73b0250ac0020ab07175b0574670d37070d22fc01b2fb0a94520932ff0586f804805800405703245802774c0132f90d12f70745b71615a90521b10815a202d3010293560083550110b101434b00b34d00c34f00d35100e35301020402830301a05b0039870724ba0384ab02a49b00f3590060af0017f00009db0d50001a905c0130cb2a401e0090342a71602a915f2ab15e2a308054308815401715301340a0706020917530922fa01b2fd07c45f0ca2ff04e6f204d05600405905044b0423f506c73f03f5ed04a15915d15715c5af15b59a05145201c7460245f701d3ff04540402e3fb0433f70395fc0375f302c5ef0230ac0022f90d12f70741b10810ab04030102915b06a3f30213560083550110b10142ad01f15d01593300734b00b34d00c34f00d35100e35301020402830301a05b0039870724b206e4ac0124a60054a301649f01849d0203590060af0017f00009db0d500074c1a905c01306f0020662a305355b0970090345430493f302100701393300720402800040b3f415301305f2fa01b2f905d2f705c2ff04e2fd07c6f204f1ae00a1ad0ac0580040570461a702d45201c7460245f701d1b10813ff04505d01940402e4570363fb0433f70394470265fc03774b02b5f302c5ef02373b0250ac0020ab04074d02745902f1ab05a1a905930102959708215b06a3f30213560083550110b101493300734b00b34d00c34f00d35100e35301020402830301a1b300905b0039870724ac0124ab02a4a60054a301649f01849b00f3590060af0017f00009db0d50005a202d0941ae00a1ad0961a70955b70ce1b115a5a908b46605775a0710aa0020ad02573a02644601905c02f1ab05a1a90593010295970823f30213560083550110b101434b00b34d00c34f00d35100e3530102040281b30099870724ba03849b00f3590060af0017f00009db0d50005a245902f0602fc01b2ff0586f80480580040570325a90692fb05f2f905d2f705c1ae00a1ad02f1ab05a1a90591a702d1b108130102930301a1b300905b0039870720005a245905c02f07f45703674b02b0ac0020ab02274701c45304f05800405704c6f90586f304e2fe01b2fd1592fb0aa2f90a82f70a75a607e3010293560083550110b101434b00b34d00c34f00d35100e35301020402830301a05b0039870724ab02a4a60053590060af0017f00009db0d50005a24591ad05c02f06f00206640a0703f506c6020915ed04a0ac0020ab02274701c45307b75309245f05444905673d02d2a305300903455b0975430491520171591581571571551561b108130102915b06a3f30213560083550110b101415d01500701393300734b00b34d00c34f00d35100e3530102040284b206e4a600549d0203590060af0017f00009db0d50001a705c02d1555ec06c3f406600306f40a0706021540aa0020ad0442a305300903455b0975430493f30210b10140070139330072040284b206e49d0200af0017f00009db0d500073d15302d0cd6f30cc3fe01d5f60240ac0020ab02274701c45307d40505505d0194470d03fb0673f70640580295a302d6e70cf5970823f30213560083550110b101434b00b34d00c,
0x10020ab0220ad02574701c73a02645308a44601905c0035a202d5970823f3021356008355]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294965952 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294965952) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294965952 12 c_Sw_m5s3_4294965952 (by decide +kernel)

theorem lb_m5s3_4294965952 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294965952 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294965952 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294965952

def f_m5s3_4294966784 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966784 : List ℕ := [0x10000000000000000000000000000000000000057800c55d8000000000000000000000000dc2580000001640000ac39400000000102007733ae973b95c6e00096cb2572a94800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003088f00000000000000000000000000000000000000000000000000000000328000000000000000000a4e13b0036000398036400000031c6000000000000000000000000000000000000000000000000003017f000000000000000000000031b86000000000c6614000000001d2e8d76b758009f8011b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c0119000000000000000000a38000000000000000000000000000000000d280000fa000000000000035000002452800000000000000000000000000000000034e00001749200000022c00a00027c551700231170000000003f00000b3000000000000000000000000000000000000000000000000000000000000000000000000000000141750000000590000000000000000000000000000000000320000000002c40000005310c000000000005800000c34d0804a24118884200ad002773a9cce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033e0000000000000000000000000000000000000000000000000000000000000000000002f327000000000a40000000000000000000000000000000000000000000cf0033a00000036e00bd58c00000000000000000000000000068db29b697a0044000d2004220d0e00000000037000000000000000000000000000000000000000000000000000000000000000000000000928000000000000000000000000000000000001c4000000000000000002460078d6645215e2e97000bedf2f6d7458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030400000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000f84fee99200000000000a780000000000000000000000fc0000000005027114000000000000000001986ebc91200d8801425666003325b6e002cc00000000000000000000000000000000000000a700000005f002ca00000000000a680000004f0f6c89300000fa002700181af4eb599eaf1486c120c0a8100c12,
0x100000000000000000000000000000000000000000000000000000000000000000000019c00000000000000000000000000000000000000000000000000000000000000000002ee0000000000000002514900000000000000000000000000000000000000000000000003360000002f000006e4000000256c400000000000000000000bb0000079de668003b1d24800002b8026e00220f0000000000a84d2f8000000000000000000000000000000000000000000000000000000000000000000000000024126003100000000000000000000000000000000411c80000000000000002de480000000000d85189de00000008aeb0000000004634c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2000000000000023b020000000c600000000000a90000000000000000000000000000000000000000000003ef28000032c00e000001a000000000000000000000ca8000090c380376a46a65b27ab51002aa00991a001970063cc25c00001a40000000000000000000000000000000000000000000000000002a6000000000000000000bf005face00000000000aa00000000000000e30013c000068803247f710025c00000000017003b0000000000f60000570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000011200000000000528000000000000000000000000000000000000000000000000000000000000000003e00000000000000000000000000000000000000000002a0058400000000218000004000008a802210e0000030000000001110000000000000000000000000000000000000000000000000000000000000000000000000000066006f8000000878000000000000000000000000000003e0000000000000434000018d5aae00000000000540003d6b769e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000189000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c557ec000c58000000000000000000000000000000000000000000000000000000000000731ddce000000000000000000000000000007212932003d00236000019c80002d47400001fb340027004723400000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b55b0000000000000000000000000000000000000000000000000000000000000002d36d000000000000000000000000000000000000000000000000000000000000168b78000000000000000000000000000000000000000000000000000000000000b7000000000000000000000000000000000000000000000000000000000000028b61e00000000000000000000000260b097381bc000098cc25e859a51000000000000000000060c29aab156aa548000000000000000000000000000000000000000000000000000000000000001198d4263b20ea000047cdc6d004780000deae56cd95a800000000000000060bd76bb4d9a99eca57bb78cc657a3cf6d1356c506baad4c1482ae0400c0000820a01605000020e1c0b0740048538040050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000002c0000000000000001450000000000000000000000146000000000001c0000000000000000000000000000500000000000103050000102000001e0000404000000000000000000000000000000000000220000400000000000000e00001fe1300421fc0285802127400000000000002bb91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034800000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000001a88600000028c000000000000000000000000000000068c0000000000000003e744000017800000026e8600000000000000000000d080000320000000805a4f400001680000001b0bc000000000344c7e800000000000000000000000000000000000000000000000000000000000000000013c000004c6c0000000000000000000000000000000000000c9080000000029600000acd7330000000078300072d5ba800015b0000000009b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966784 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966784

def c_Sw_m5s3_4294966784 : List ℕ := [0x13002040ad14260309040b0ca6ab0c92a401a2ab0512a70756a608f40605c5fe0b32a908e6b208d41204660a0420aa0030b107362808c0ad06a43008b5ec0850040113f41032ad01b00701c00908458008a5630c855b0895570889330344d804f4ba02b4b20374ae01349d0120af0027f00009db0fd0002a22051530020ab0c72f80282fb0c62fd1412ff0c53030279870400003002f61b10aa0283010452f70742f90c72fb0c62ff0c52fd0c41b00b76ee0c35960440560050590a944e14045913f48513e05d0504460c220600820513d5fd13c5f213b2030242010231ff0221fd0211fb0206290735ea0060b010573c0303560a830302705b0049870404d804f4ac0094a301049b0012090077f00009db0fd0004494053f50a913a1ae00b1ad1391ab1381a91371b10871a70865a91365d51351b300a9870400004844584050590a90ae3531343510ab34f0aa34d0a934b0a83550c12061339870403590ad9db0fd0003560a81325ec08520400820302d5fc02e0aa00320702f2010b11ff0b01fd0af1fb0ac0ad02a4ac00949d0122090070af0027f00009db0fd00073d3f53570b01050160080c05430bf15a0141591061571051551041531030031316a50722aa01a2ad01b15d01500707e0009324054023fa3f63f43f22a82a62a42a210413000801100505b55205a0004022a815900600210612f0080110050be54a0bd0003fa2a615700600210512e00801100504e54603c0003f62a415500600210412d00401100908454404d0003f42a215300600210312c2aa01a2a912b2a712a2a51292a31280006d02ac1021275b712605600505904c5a603605b0049870400004674561ad05c10112559e12405800505703b5a908305b00498704000045944e1ab05c10000505703b0590715a908259a07005b00498704000045944a1a905c0bb1235981220580050570395ab0bc05b00498704000045b4481a705c0b91211ae00b1ad1201ab0bb1a90b91a70b71b300a9870400005971b00b70bb1aa00b59600c1a906f1a706e05c00505911f1af11e1ad11d0570436f90596ee0ba1b300a05b00498704000045944e4462fb2f82f61b00ff00b1a90b91ad05759600c1a706e05c0050570436f911c2fd0266f711b0590811af06d1ab0b86ea0581b300a05b00498704000045944a4462f92f61b00fe00b1a70b71ad05759600c05c00505703a6fb11a2fd0266f71190590b61af06c1ab0b51a90b46e80801b300a05b00498704000045b4484462f71b00b211860a0420aa0030ad04b5fa0b24ba02b4ab00e0af0027f00009db0fd0002010b00b11175fc02e0aa0030ad06b5f20b14ac0094a30100af0027f00009db0fd0001ff0b00b01165fc02e0aa0030ad0415ee0b04ac00949f00d0af0027f00009db0fd0001fd0b00af1155fe0b30aa0030ad06a5ec0af4ae01349d0120af0027f00009db0fd0001fb0b00ac00820302d2010b21ff0b11fd0b01fb0af5fc02c5fb04b5f306b5ef0415ed06a0ac0030ab03574d1143520ae3551130b10065eb10235110134f10034d0ff34b0fe3571122070ac2050349320404ac0094ab00e4a301049f00d49d01249b0013590ad2090070af0027f00009db0fd0009870400342040082070ac9320402030242010231ff0221fd0211fb0202090079db0fd0009875eb1020082030242010231ff0221fd0211fb0205ea0060b00030ab06975b1110ad01974a1102050349320402070ab4ba02b4ab00e49b0012090070af0027f00009db0fd0009873511010082030242010231ff0221fd0211fb0205ea0060b00030ab03574d10f0ad02574210e2050349320402070aa4ac0094a301049b0012090070af0027f00009db0fd00098734f1000082030242010231ff0221fd0211fb0205ea0060b00030ab03574d10d0ad01873e10c2050349320402070a94ac00949f00d49b0012090070af0027f00009db0fd00098734d0ff0082030242010231ff0221fd0211fb0205ea0060b00030ab07f74f10b2050340ad02a9320402070a873c0a74ae01349d01249b0012090070af0027f00009db0fd00098734b0fe10a4461097ee1087ed10705a1067f100149a1053f407e0060a69320409861040ae1037f31027eb1017e91007e70ff7e50fe7e30fd0009db0fd,
0x173a3002051a91520890cf40a09000201100504e00901600701c3f70633f309993303460205d5ef0415eb0d44b203749f00d49b0017f00009db0fd00075255a5475422050ad0880aa3010b61ad10105d00c46604a45a02945e03d45701744f03244b01e44903044701d75a07b74e03175205d74b01974302573f01873d02a73b0380ac0030b10060ab0425ff05c5eb01f60309060b0462040ae3fb1665970a74070d34300d24030d13f70d03f307a40b0cf4130620020845630c855b08955708855316554b1645471636d01022ad01b93304715d09258008a54404d5430ce3560a84ba02b4b20374ae0134ab00e4a301049f00d49d01249b0010af0027f00009db0fd0002a21530840c61b107400045f45b45644e44a4484463001ac05c0aa0742f60aa9870400003001b10741625ae1611a800b1af0331ab0525aa0390560050590c52ff0982fb0792f70b26fa0c21a70b91b300a05b00498704000045f45b45644e44a4484463001b01ac05c0c60282fd0262f90586f70536eb08130302798704000045644a3002fe2fa2f60590c500b1af0331ab0521a90705aa07859b07105800505703a1b300a05b0049870400006fa45b44e44a1b01ac1a605c0c200b1ad0361af0331ab0521a90705a704c5aa07859b07105800505703a1a70b945a02945701744b01e44903074e03174b01973f01873d02a5ff05c6fb0491b10453560a81b300a05b0049870404ae0134ab00e49f00d49d0127f00009db0fd0004063012050ad05c0b600b1ad0361af0335a704c5aa07805800505703a6fb0493000ad3551601ab1001a90bb1a70b945800f45a02945701744f03244b01e44903074c02c74e03174b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10065eb0ba4470b605d0ae1b10ab5970a73560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009324314124064023fa3f63f22040ae0c22060082030242010231ff0221fd0211fb0202090079db0fd0005eb4462040ba0616e70cd0580053000ad0570443550775970a773a01d3560a805b0049870400009324473f220405c0b60082030242010231ff0221fd0211fb0202070505ea0060b00030ab03574d00f4590915a80861a600b1af0972ff15f1ab0962fb0ba70715e6ef15d1ad0571a906f2fd0262f90586f70cc6eb0953000ad3550770ad03873a01d44600c5970a73560a81b300a9870404ac00949b0012090070af0027f00009db0fd0009324124023fa3f63f22041b005d0ae0082030242010231ff0221fd0211fb0202070505ea0060b00030ab15c77915b48515a5d41590ad03873a01d44600c05c0453000aa2f70743560a89870404d804f49b0012090070af0027f00009db0fd0005964312041b10ab1581b00b70005973f20a70606a205f40303e2a801a6f705e2a50c92ab0512a70755a60366aa0ca6a608f1ac00b40a0764060491af0336fe0946fa03a5aa0390560051a90bb1ab1001a70b905d00c45e03d45800f45a02945701744f03244b01e44701d75205d74c02c74e03174b01974302573f01873b0380ac0030ab02e5970b70590b66030935ff0485fd02d1b10ae6e81572020083000ad20702f2010b11ff0b01fd0af1fb0ac35515634b0a70b10b373d1554490a94041543f81533fc1524101514141500040113f41032ad01b00701c93304715d0920090842050ab56414f56014e55b0895570885540cb54c14d54814c54404d3560a81b300a05b0049870404b20374ae0134ac0094ab00e4a301049f00d49b0012090070af0027f00009db0fd0002a215300208414b5ec14a2060082030242010231ff0221fd0211fb0205ea00649d01249b0012090077f00009db0fd0004482040b10b30082030242010231ff0221fd0211fb0202070505ea0060b00ae7591494651485b41470ab03574d00f45909105c0455a80873560a89870404ac00949b0012090077f00009db0fd0004154114053fd3f934a3012041b10ae1466081452020080ac00320702f2010b11ff0b01fd0af1fb0ac3560a84b81442090070af0027f00009db0fd0007582040b00aa0ae0aa2f70741b0143987040000932354,
0x12a801a2ab0726a40a141204640405460a0425fc02e0aa0030ad06b0b10065f20e95eb01f20405756309e2ad01b2a50652a30645550a04ba02b4ac0094a301049b0010af0027f00009db0fd0009324313fb3f22a615700505701a2ab0e82a90e70006932ac2a62a42a205804c5a60360580051ac0700570436fb0496f90663000ad3550de1a70b945a02945800f45701744b01e44903074e03174c02c74b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b100605d00c5eb0ba44705740318e3f70e23f50e140708f6a318d69718c69518b4050a16a70516a50722aa01a2a908e6b208d41207940a0df5570dc5530db54709d1b10ab2ad01b5970a72a50652a306456309e55a09f5550a054507c3560a805b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009324313fb3f22a62041570050570961aa00b1af0971a706e1a906f2fb18a2ff0e62f70802f90581ad0577061896fe0e56e90e46eb0952fd0266f70cc3000ad35507705c0050590610570446e70785970a773a01d3560a81b300a05b00498704000093244741340b4023f63f43f22041b00571882fc0571ac00b1ab0962fb0797141871af0971a706e1a906f2ff0e62f70802f90586fe0e56e90e46eb0956fa0e33000ad05c00535507705906105704473a01d4460894061863f70e26971853f50e16951844020606a60e06a205f2a801a2ab1834201825701816b31802ad01b6e707840a0df2a50652a306455a09f54709d54507c5970b73560a81b300a05b0049870400009324123fb3f22a62041b015700507900b1ad0361af0335a705e5aa0390560050590536f603e1ab1003000ad1a90bb1a70b945a02945800f4570173550de44f03244b01e44903074e03174c02c74b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b100605d00c5eb0ba3560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009325964464033fb2041b008917f2aa01a2a917e69a17d3fa0ae2050734300d26d01024070d34030d13f70d02a70dd0090165970a72a50652a30642ad01b4130623f307a58008793304756309e5570dc5530db54709d54309c00015c1571520030730523010b61ad10105d00c45a02946604a45701744b01e44903044701d74e03175a07b74b01973f01873d02a73b0380ac0030b107362808c0ab04260b0465ff05c3560a84d804f4ba02b4ae0134ab00e49f00d49d01249b0010af0027f00009db0fd00059643141240620515715207317c15a01415917b15717a1550d615308a00058015c0871791aa00b1af1781b10871a70865af1775b71761ad0da1a90d95ab1755a909105c0050570440590615970a76e70783f30995eb17445e03d75209a46604a45a02945800f40405473a01d75a06974e07f74c0355fc02e3560a81b300a05b0049870404ba02b4b20374ae0134ac00949b0017f00009db0fd0004472050ab0860cd3000282ff1732fd1722fb1712f91702f716f3030279870400006e73f207816e15601415516d15916c15b16b15d0151b10740009323001a71520710c42fc0282f90d81a800b1ab0526ee0c31af0335aa0390560050590c52ff09844e0892fb0796fa0701a70b905d00c2f70b25970b71b10743030271b300a05b00498704000045b45644a4484463001ac1520520701a800b1af0331ab0525aa07859b07105800505703a1b300a05b0049870400006fa45b44a1b01ac1a605c07002d5fc02c2020080ac00320702f2010b11ff0b01fd0af1fb0ac0b10b320508974d00f4590bb1a800b1af0331ab0525aa0390560050590c52ff0982fb0796fa0c273b16a0ab09a75303d45f0aa2f70b21b10741a70b93560a81b300a05b0049870404b20374ac0092090070af0027f00009db0fd00045b45644e44a4484463001ac15205c08901100508b00307a43108c3f201f0090d76290735ea0060b00030ad0885800d655b09b54603c5430d515401415b16915916815716715d01500701c1b10740ab09a9330344d804f4b203749b0010af0027f00009db0fd000752,
0x10b11ff0b01fd0af1fb0ac5970a73f30473560a84b20374ae0134ac0094ab00e4a301049f00d49d01249b0012090077f00009db0fd0002040b002d0453000749870400001b105c03601415b05815503c15905a2a905f54704e55305b6a306000401100304f40a0766fe1b84060493f71b75af1b66fa07040406640303e3000282ff03f6f80565a90681ae00b1ad0365a704c6eb08105800505703a2fb0ff2fd0266f70332f90fe1a70b92f70b21ab1001a90bb05d00c1530655970a70090163f304754304d15705715d01500701c9330343030271b300a05b00498704000045f45b45945644e44a4484461b003301415505215b05815905a2a905f55305b6a306000401100304f4060496fa03a40a0766fe09440303e4040663000282ff03f2fd0266f80431530650090163f304754304d15705715d01500701c9330343030279870400006f645f45b4592fa2f82f605703a0331ae00b1ad0365a705e5aa0390560050590531b300a05b0049870400006f745b4561b01aa1a81a605c0330842a31b50090163f304754304d9330340001530650c02aa01a2a71b42a51b32a31b20090163f304754304d2ad01b9330340002a815b0580722aa01a2a71b16a40a12a50f32a30f25550550090163f304754304d2ad01b9330340004052a815500505201a2a90a52a50a415801415b1b01530842a31af1550552ab0512a70755540676a60a30090163f304754304d1570572ad01b15d01593303400040b40740500304f07a0020110050eb00904f54304d69304700701c9330340003f30470bf15a0141591ae1550d51530ce15705715d01593303400054304d0e82aa01a2a90e72a71ad2a51ac2a31ab2ad01b9330340006930470282fd0262ff03f6f705e6f804305600505904c5a60361ac0522fb0ff2f90fe2f70b245a02945800f05d00c74e03174c02c45701744f03244b01e44701d5ff0485fd02d74b01974302573f01873b0382020080ac06420702f2010b11ff0b01fd0af1fb0ac0b10b315304d4490a95970b75450924041aa3f407e2050343011a91b11a815c0470060a63560a830302705b0049870404ae0134ac0094ab00e4a301049f00d49b0012090077f00009db0fd0009330340655970b71b10453000ad45f1a745b1a646f1a54611a43550c16131a36051a26031a15ff1a005d0502060084460ba2030242010231ff0221fd0211fb0205ea0060b00640ad05820504f4310ea58008715d0159870404c219f4b40a24b20374ae01349b0012090077f00009db0fd0009323f300904f19e1ae00b1ab19d1a719c1ad0da1a90d95bf19b1b10f05b119a5ab1990580050570441b300a05b00498704000059646e46045e45a4473f305c06502d5fc02e2020080aa00320702f2010b11ff0b01fd0af1fb0ac3560a84ac0092090070af0027f00009db0fd0002040b00ac06419815a0141530cb1591975521965551951550f155719440303e6f705e5a60361ac00b4040664060491af0336f80436fa03a5aa0390560050590ee1a70b91a90bb1ab10005d00c1b10f05970586e60ed3000ad3550ec45a02945800f74e03174c02c5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10b345701744f03244b01e44903044701d15705793304774b01974302573f01873d02a73b0383560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090077f00009db0fd0003f320415c0ad0090580ef05c0453000741b00b79870400006e75974460090580b71b10ef59600c05c0050570946ff07640b1930590ee6e60ed3000ad45e03d3550ec44701d75205d73b0380ac0030ab02e6030935fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10b34490a94041923f419120504f3f201600801100508b43105700307355a09f5550a015304d54507c54309c00701c5800879330473560a805b0049870404b20374ac00949b0012090070af0027f00009db0fd00015c1570571900aa0030ad0d40b10d762918f5ea0994d804f49b0010af0027f00009db0fd0004303f320500904f0573f30eb6930583fa0be2a70dd2a50652a306454a0bd0040110030730090ea2ad01b00701c15304d58008793304754507c54309c00043115c15705708e6b208d,
0x11b103605d00c4470080b10065eb01f2040075970a73f30473560a81b300a05b0049870404ba02b4ae0134ab00e49b0010af0027f00009db0fd0006f700d03345a1bb05800505704345e03d44f03244b01e4490306fa0e36f906675208845701774b01974302573f01873d02a30001a0ac0030ab0f860b0466050f94061ba40506741306240d0fa5631b955d0fb55b09b5560f155505554603c00201115401400506015b0f41590a56a60e06a205f2a800945800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a70090163f304754304d15705715d01500701c9330343560a805b0049870404b40a24ab00e4a301049f00d49d01249b0010af0027f00009db0fd0004020090282ff03f2fb0592fd0266f80566f705305800505703b2f906d2f706c5a90681ae00b1ab1001a90bb1ad10146604a75a07b45701744f03244b01e74b01974302573f0180ac0030ab0421a707145800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a73f30479330343560a83030271b300a05b0049870404ba02b4ab00e4a301049f00d49b0010af0027f00009db0fd00060a30001a01a0020110050090090163f304754304d00701c9330340004022a80090f715801415b0581550fb56206255c0fa41204640c0f960a0426040f80aa0030ad01a0b10065eb01f2040071530653f304715705715d0159330344ba02b4b40a249b0010af0027f00009db0fd0002a800301a0282ff03f2fb0592fd0266f80566f705305800505703b2f906d2f706c5a90681ae00b1a70713010b64070a36a70512aa01a2a70f52a50a42a30f61ad10146604a75a07b60b0464130625630f71580141550201ab1001a90bb45701744f03244b01e15b05874b01974302573f01845800f74c01d1b103605d00c4470082040071530655970a73f30471570572ad01b15d0159330343560a83030271b300a05b0049870404ba02b4ab00e4a301049f00d7f00009db0fd0002a80ad00301a0752a601a2ab0516a60a340605c5fe0312a50f32a30f274f02945b03345e03d45701744f03244b01e44903075208874b01974302573f01873d02a55b09b54603c45800f74c01d1b103605d00c4470082040075970a70090163f304754304d2ad01b9330343560a84ae0134ab00e4a301049f00d49d0127f00009db0fd0002a81550ad0030200410ac0030ab02e5ee0635fd0543f604e40505254603c15401415905a55305b15b0580b10065eb01f2040071530653f304715705715d0159330344ac00949f00d49b0010af0027f00009db0fd0004022a800500901415503c15905a54704e55305b00401100302015b0582a901d40307d3f70635fb04b5ef0410ac0030ab0350b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac0094ab00e49f00d49b0010af0027f00009db0fd00074c01d1043fb0e93f50852a50a42a30f61580141550555540674040545fc02c5f306b5ed06a2a702040307d3f70635fb04b5ef04115b0580ac0032a901d0ab0350b10065eb01f2040071530653f304715705715d0159330344ac0094ab00e4a301049f00d49d01249b0010af0027f00009db0fd00074c0030200110030670050525550554040541540145fc02c15b0580ac0032a901d0ab0351590f50b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac00949b0010af0027f00009db0fd00074c2a702001100306700504e4040543f70635fc02c5ef04155505554603c0ac0031540140ab03515b0f41590a50b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac00949f00d49b0010af0027f00009db0fd00074c2a901d0380ac0030ab08673a01d0b10065eb01f2040073f30473560a849b0010af0027f00009db0fd00044700805005c0050590610570442060084460ba2030242010231ff0221fd0211fb0205ea0060b002d6e70785970a73f304705b00498704049b0012090077f00009db0fd00020400705d60309375303d45f03345a02974e0315ff04845800f74c02c5fd02d1b103605d00c45701744f03244b01e44903044701d74b01974302573f01873d02a73b0380ac06420200820702f201,
0x10566f903f0580052fe02805703b2fb1bc2f90b82f70b55a90831aa00b1a90111af0101a707130103e2fd0266f700d1ad10145701746604a74b0fc75a0690aa0030ad04b5fa07d40200945800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a73f30479330343560a83030271b300a05b0049870404ba02b4ab00e49b0010af0027f00009db0fd0000000592fa0282f90d82f70b42ff03f6f805605800505703b5a908230103e2fd0266f700d40200945800f74c01d05d00c4470085970a73f30473560a830302705b0049870400001a901106d2f80282f706c2ff03f2fb0596f805605800505703b5a906830103e2fd0266f700d40200945800f74c01d05d00c4470085970a73f30473560a830302705b0049870400001af0100bc5aa0391a600b1af0681ab0831a90825a803b0560050590531ad10145701746604a45a02974b0fc75a06974e07f0aa0030ad04b5fa07d40200945800f74c01d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966784 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966784) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966784 12 c_Sw_m5s3_4294966784 (by decide +kernel)

theorem lb_m5s3_4294966784 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966784 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966784 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966784

def f_m5s3_4294967024 (x : Fin 5 → Bool) : Bool := (4294967024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294967024 : List ℕ := [0x100000000000000000000000000000000000052bb160810036c000048000000000574000047000000000570000098d2800000000280003e3b6ca00afd6800008dc6a33188b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a000000000000000000000000000000000000000000000000000000000000000000000000000019000000000000968017f200000000880000000009f000000000000000000000000000000000000001d377925d800000000000000000000000047c0000000000000000029f4ea6d32960000001a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa000029000003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a800000bae8002f0000000000000034558006400000000000450000020000000000000000080000000000000000000000000000000000000a980000ce000000000000000000000a83a5700435880000000a2000000000000000000003a00000000024c00000000058000000000004900000c21fa7c863821104980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001051572d84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186c2a949740000000f20026c48000000000009500000000000000000000000000000000000000000000067800000036801060000001667589a189200000000000000019800000000000001980000000028d45a250cc800bcb06231087c38c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c00000000000000000000000000000000000000000000000000000000000000000000000000000003ec8cec000000000e78e800009d000000000004f40000000000000000000000000000000000018aa23d285400000000013b000000000004a00000000000000930008c69341f8d6b937884140d0780c0e17,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016400002aad158003a22c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038800004a0055c005c4a00000002f800000039958000000000c09600000000000000000000001c400000000000000000000000f4000000002b2000000000000029ee7140014c560000000008da3d6c00000000000003919c0000000000000a14c8ca006480000277d1c0f60000002ac000000000d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009100000c7000000000284780000bc00000004d5900000000010e9e000000000000027e00000000000000000000000000000000000000000000000000026e00003aa4b2b00000b0000000000009e000000000000000090ca40000000000000000024e000000000157ddc80000000014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000820000000000d800008600206000000096000000001080000000000038c0000000000000000000000000000000000000000000f000000000000000000000130000217070040a0000350000000000000000000007c0000000000000404000027d2400009b4d669337f800380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc8bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba9891200428000000a098562007000000004780000eb00000000000002c76f000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169002b80000000000000000000000000000000000000000000000000000000000005aac4af0000000000000000000000000000000000000000000000000000000000000e15600000000000000000000000000000000000000000000000000000000000005680000000000000000000000000000000000000000000000000000000000006ab4ae200000000000000000000000000000001680000964a9809b97000000000000000000000312f982dd6cb55a0000000000000000004180000004140000000000000000000000000000000000bdacd76c365b567002a5bd6db82a1bb6c6fb71cd5eb5db80000000000000271208a995e96538985e3197cbb004712f0948c283423003d880b80480800007a9b8180600001f01e0702000007c80400d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000a00000007a000240000000007f0000000000000000000000000001a800000000001e60500001e4f1000005a0000000001900001e01100001de047e3f5fcd100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a400001dc00000016d9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a880000250000000395180000001480000000011c000000000741b00000000000001c8000000000ca0000000000000000000054000000000000001db3400000007c00000005866000000000842ed200000000000000189100000000000000000dc50c30000000267b8004854770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294967024 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294967024

def c_Sw_m5s3_4294967024 : List ℕ := [0x102c7f00009db0ee0006e84494463f23012a22051520ab0bf13e6a113d55113c2aa0202a90580040160090142ad01d0070072a709b2a50975430680009324013f22a21590020bd13b54813a00401600901454307d0003f83f21550060020b81396b21382a80202a50bd5631372ab0c76a60c62a70c500401600913655707c15600e15b0c40030b62ad01d15d00d0070071590a11550a000093254b4134073fb2a21520b700e15707c15b0c41590a11550a055604f54a0570004073fb15c1520030b605700209a54b09f0003fb3f42a21530060b50020ab0320b10250ad0365f30565eb0374a200449d01049b0030af0017f00009db0ee00073d2010910c35f20320aa0020ad0275ec0910b10255eb04b4a200449d01049b0030af0017f00009db0ee0001fb04b00920502b1ff03120301c2010561fb0c35ed0c25fc0465f20320aa0022070171fd0900b10b435313535113434f13334d1320ad03673c04e4481316e81303f307b6e707a3560b34ac0134a200449d0102090080af0017f00009db0ee0004463f53010590b400920509e2070c12030422010371ff0411fd0401fb04b5ea02549b0032090087f00009db0ee0004463f235235034e34c0b10b40b834f0b53510b635312f35512e34d0b434b0b320612d98703f3590b79db0ee0003560b30921b10c05960260006f94463f22fc2f605d0bf01400804d54304515a00e1570f71590f81550bf15309a0030996a512c2aa0202a70f62ad01d15d00d0070070009324054023fa3f63f43f22a82a42a209912b00801600509d55209c0004022a81590060020f812a00401600912954a0790003fa2a61570060020f71280040160090bf5461270003f62a41550060020bf12600401600909a5441250003f42a215300600209a00e15706715309a1550bf54201400801600512469a12300309915d00d00700715b04415909b6a50be0009324053fa3f22a72a42a20f612255712115400e15309a0080160051200030996a511f69611e15d00d00700715b0981590971570bd0009324074053f62a52a20f511d55411c00809615200e15511b15d00d15b0bc1590bb1570ba0009324074053f42a30f411a2aa0202a91192a71182a51172a31160006d02ac0f31155b71140560060590955a609405b00598703f0004674561ad05c0f211359e1120580060570555a904c05b00598703f00045944e1ab05c0f11115a805505600605906659a06505b00598703f00045944a1a905c0f00060570930590645ab0b959806305b00598703f00045b4481a705c0ef1101ae00c1ad10f1ab10e1a910d1a70621b300b98703f0005971b009210c5f20320aa0020ad0435ee0924a200449f0180af0017f00009db0ee0001fd0b009010b74c0285fd0311fe00920301c20101f1fd0921fb0915f201e5fb01a5ef0435ed0270ac0020ab01574310a3520b83551090b10255eb0f33510f234f0f134d0f034b0ef35710820709020501993203f4ac0134ab0114a200449f01849d01049b0033590b72090080af0017f00009db0ee00098703f01920400920709093203f2030422010371ff0411fd0401fb04b2090089db0ee0009875eb0f30092030422010371ff0411fd0401fb04b5ea0250b00020ad03974a1070ab01574310620501993203f2070b64ab0114a200449b0032090080af0017f00009db0ee0009873510f20091ff0311fd0921fb0915fc0285ef0435ed0270ac0020b10255eb0f12031052011040ab03874f10374d10220501993203f2070b54ae00a4ac01349f01849d01049b0032090080af0017f00009db0ee00098734f0f101920400920709093203f2030422010371ff0411fd0401fb04b2090089db0ee0009875eb34f0f10092030422010371ff0411fd0401fb04b5ea0250b00020ab0157431010ad03073e10020501993203f2070b44a200449f01849b0032090080af0017f00009db0ee00098734d0f00092030422010371ff0411fd0401fb04b5ea0250b00020ab0157430ff0ad03673c0fe20501993203f2070b34a200449d01049b0032090080af0017f00009db0ee00098734b0ef0fd7ed0fc7ef0fb3f20fa4460f90060f805a0f77f100349a0f693203f9860f50ae0f47e70f37f30f27eb0f17e90f07e50ef7e30ee0009db0ee,
0x174d03574301245b05b45907244f02a05600605d05959f0481a609e0590426fb0846f90df2f90401b10372070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a200449d0102090080af0017f00009db0ee0003002fb2f604204d2aa0200090142a90472a704454304515a00e1591611550b80030b61530b53fa0295f201e74301244f02a1570e059f0851a800c1ab0de1af0a81ad0a72a50f52a30f42ad01d15d00d0070073f502b3f303e40602d4040333f70733f90509330192040092030aa1ff0315fe0245fc02874f00f74d03545b05b45907205600605d02620101f44701b5fb01a5f105c5ef0435ed02773b0235eb0530ac0020ab09e5970920590426fb0846f90df1b10372070171fd0900b10251fb04b3560b31b300b05b00598703f4ae00a4ac0134ab0114a20044a102c49f01849d01049b0032090080af0017f00009db0ee0003002fb2f81a609e00c1a90511ab06c5ab0705a103c05c00605705b45a00f45003b1af0a81ad0a70590426fb08474e03874403a3560b31b300b05b00598703f4ae00a4a40347f00009db0ee0002fb2f81b01a60ab09e1605b60a970715f46602f75a05a0aa0020ad03073e03d44a06659a0651a800c1ab0de05d02644706f6e715e1a70415970921af0a81ad0a76fb0840b10253560b31b300b98703f4ba02149f0180af0017f00009db0ee0002fb1b00590420b95aa04945a00f74e0380aa0020ad03673c04e4480645980630b10253560b34ae00a49d0100af0017f00009db0ee0006fa1a70590410020ab0150ad03074301273e03d44f0a644a07105800605704159c0cb59f0481a600c1a915d1af0dd1ad0dc1ab0db05d0264470406ef0da6ec15c6ea15b5970920b10253560b31b300b05b00598703f4a200449f0180af0017f00009db0ee0002f92f61b004015a44d0697410830ac0020ab01574301244f02a0b10253560b34a20044a102c0af0017f00009db0ee0006ed59e59d0570410511a800c5ab0701a705905c00605906f6e715905705245a00f44e01274e0387420150aa0020ad0235970921af0dd1ad0dc1ab0db6ef0da73a01b0b10253560b31b300b05b00598703f4ae00a4a200449b0030af0017f00009db0ee0004472f92f61b00400d92f606e2f90d82fb0d72fd0d62ff0d530306d98703f0003001b10370422020092010371ff0411fd0402070d420509e05c02e30006e2f70d92f90d82fb0d72fd0d62ff0d51b00c15ea0251fb04b30306d98703f49b0032090087f00009db0ee0000b102500c1ab06c1a70825a11581af0815b71571ad06b1a90515ab15605800605715546715445b1534511524460c160b1515ff1505f514f05d0d42060092030422010371ff0411fd04020509e5ea0255970921fb04b1b300b05b00598703f4ba0214ae00a4a403449b0032090087f00009db0ee0001b00b10c114e2aa0202a914d2a714c2a514b2a314a0006932ac0c200e15b04515906815706715507d15306a5420a50020160050d34310d26d00f33f209e0090d16290d02ad01d15d00d0070075ea0259330194d80cf49b0037f00009db0ee0002050b109e0c15ea0250b00173560b349b0037f00009db0ee0004462070c100e15b04515906815706715507d15306a5420a50020160050d34310d23f209e0090d16290d05ea0250b00020ab0bf6d00f32ad01d15d00d0070070ad0369330224d80cf49d01049b0030af0017f00009db0ee00073d4463012050bf0ce1b00925a103c59602605c0060570c805907a6e607b3f20bf6e91494481481530b52a30f43f502b5ed0c200700740602d40403345003b3fc0cd3fa0299330195fe0a25fc04674403a5f40cc5f20323560b305b00598703f4ae00a4ac0134a40344a200449d0107f00009db0ee00073d4463012050ab0bf04d2aa0200090142a90472a70442a509854304515a00e1550b83f90505f114774006944c14659c0cb1a600c1af1451ad1441ab1431a91425981410580061b102e05d0bf6f81402f713f1570792fd08054b0b71590bd0030b66ee0a44120a340602d40403340007f3fa0292ad01d15d00d00700760a0ca5fe0a25fc0465f80c95f20329330220570c83560b31b300b05b00598703f4ba0214ae00a4ac0134a807e4a20044a1,
0x10a33fa0292040091ff07720301c20101f60a0765f201e5fb01a5ed0270ac0020ab01575b02f7430124670e744f05270708a6ef0802fc0402f70411b10371a706d54a0792070171fd0900b10251fb04b3560b31b300b98703f4ba0214ae00a4ab0114a200449d0102090080af0017f00009db0ee0009323f23001ac1570570880b800305754b0a00003fb3f83f21550060840962a209a00305754b09f00901400700754306a0009323fb3f43f215306e09a2a309600305700901454b09f54306a15200e1590ae1550ac1570ab15b0ad15d00d0070073f502b3fa0293f303e9330192040091ff05d5fe02474f00f45b0ef20301c20101f44904e5f201e5fb01a73d0365ed0275eb0530ac0020ab01574301244f0426ef08005d0592fc0402f70411b103759f0482070171fd0900b10251fb04b3560b34ae00a4ab0114a200449d01049b0032090080af0017f00009db0ee0003001a706d0a605800605705205b00598703f0006ee59e44f05c0420020ab03a0ad02374503b73a01b45103c44602605c16d5a00821a600c1af16c1ad16b1ab0e51a916a5970920b10253560b31b300b98703f4a403449b0030af0017f00009db0ee0002f71b004104f00209a55707515200e15916915b16815707c2a50f51550a82a30f415d00d00700740602d3f70733f502b4040333f303e3f90504030899330192040092030aa1ff0315fe0245fc02874f00f74d03545b04945905e5ab0545a904c1aa00c1a90651ad0f259b06645704a20101f44b03d74b0395fb01a5f105c73f0305ef0435ed0275eb0530ac0020ab0a74661671a70411af1667061656fb0886f90b06ef0af05d02644706f6e71642fe06e2f90402fb0420580845970921b10372070171fd0900b10251fb04b3560b330306d1b300b98703f4ae00a4ac0134ab0114a102c49f01849d01049b0032090080af0017f00009db0ee0003002fc2f604009e00304f55707c0009324074054023f22a42a215707c1630020b85550e60004053f83f21550060a806e2fd08a2ff0882f90402fb0427060a96fa0492f70e55b70e45ab0543010a41aa00c3fa0291ad0741a908520400959e0a646602f45a00f1ff03144e01220301c20105675a05a74e0385fc0467420155f20322070171fd0900b10251fb04b3560b330306d1b300b98703f4ba0214ae00a4ac0134a20042090087f00009db0ee0006f86ee1b01ae1a60ab0590a700c1ad06b1a90511af0811ab06c5ab0705b70b15a103c05c00605705246602f45a00f45003b44e01275a05a74e03874403a7420150aa0020ad0a71a70846fb0886f90b06ef0af2fe06e2f90401b10372fb0420b10253560b330306d1b300b05b00598703f4ba0214ae00a4a40344a20040af0017f00009db0ee0003002fc2f605808404d2aa0200090142a90472a704454304515a00e1590bd1550b815709e0030b61530b540007f5f80e37490e24550e16f51622a50f52a30f42ad01d15d00d0070073f502b3f303e3fa02940602d4040333f70733f90504030899330192040091ff05d20301c5fc0285fe0245f201e74d03574f00f74301245907245b05b44f05205600605d02659709220101f44701b1b10376fb0886f90b06ef0af5fb01a5f105c5ef0435ed02773b0235eb0532070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a807e4a20044a102c49f01849d01049b0032090087f00009db0ee0003002ff1a60ad0580a70c76a60c62aa0202a70c52a90876a30860040160090142ad01d00700755707c5430670009324074023f22a42a215700209e00e1530b52a30f41590ae15b0ad1550ac1570ab15d00d0070073f502b3fa02940602d4040339330192040091ff03120301c20101f5fe0245fc0285f201e5fb01a5ed0270ac0020ab01574f00f74d03574301245b05b45907244f02a0560061b103705d05959f0482070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a200449d0102090080af0017f00009db0ee0006fa6f86ee3002f61a705808400e1530b52a30f41590ae15b0ad1550ac1570ab15d00d0070073f502b3fa02940602d4040339330192040091ff03120301c20101f5fe0245fc0285f201e5fb01a5ed0270ac0020ab01574f00f,
0x10545a904c1aa00c1ad0f246602f75a0761af04244e05a60b07745a00f0090141a90f01b102e45704a44d06944b03d44701b74e0243f304005d03774b03974108373f03073b0235ff05d54304515d00d0070079330223000193560b31b300b05b00598703f4ba0214ae00a4ab0114a102c49f01849b0037f00009db0ee0004591ff1a60ad02f04d2aa0202a704415a00e15909c2a908755309d6a308615309a0040162ad01d15d00d0070079330223000190004023f42a42a215615400800204d0202ab04d2a704415a00e15909c2a908755309d6a30860040160030b615306e3fa0eb6ee04215707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb07105800605702a0090145ab08b5a907859f0b25430452ad01d15d00d00700793302230001905b00598703f00045b45945644f44c44a4463f21af05c04204f55707500201615200e00508615b0471590586a20872a80993fb0a46ef17215707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb0710580060570555ab08b5a90781ae00c1ab0f11ad0f246602f45a00f75a07674e0240090141a90f01b102e45704a44d06944b03d44701b60b0775ff05d3f304005d03774b03974108373f03073b02354304515d00d0070079330223000193560b31b300b05b00598703f4ba0214ae00a4ab0114a102c49f01849b0037f00009db0ee00045944e1ff1a60ad05a00920301c1ff0775f201e60a07674301275b02f44f02a4670f259f0741ac00c1af0781ab04c1a90f05a805545803505600674c02805907a5fd03145704a20101f44b03d44701b20503e1b102e74b0395fb01a73f03073b0235eb05305d0376e607b3000192070171fd0900b10251fb04b3560b31b300b05b00598703f4ba0214ac0134ab0114a200449f01849b0032090087f00009db0ee0003f31a60ad0400aa2020091ff0312070171fd0900b10251fb04b3560b32090089db0ee0005fd2042000310371b10400001a605d0370160051710030a53f20c059602644701b73b0230ac0020091700ab0405430456930c22ad01d0070079330223000190b10253560b349b0030af0017f00009db0ee0001b105d04004515a00e15906815706715507d15306a15d00d9330223000190005430450cd3fd0ce5f40cc2040095a103c1ff03145003b20301c2010565fc04674403a5f20322070171fd0900b10251fb04b3560b34ac0134a40344a20042090087f00009db0ee0001b10ab05d0400815b70b11ae00c1ab06c1ad06b1a90515ab07046602f75a05a5a103c45a00f45003b74e03874403a0aa0020ad02373a01b4460265970920b10253560b31b300b98703f4ba0214ae00a4a403449b0030af0017f00009db0ee0001b01a605d03700c1af0811ad06b1a90511ab06c5b70b15ab0705a103c46602f45a00f45003b75a05a74e03874403a0aa0020ad02373a01b1a70594460262f70415970921b103705c0190b10253560b31b300b98703f4ba0214ae00a4a403449b0030af0017f00009db0ee0003000190a95b70e470708a46602f75a05a0aa0020ad03974a04a45605f6f60ea1aa00c0580061af0b21ad0741a908505705259e0426ef0802fc0401a706d44e0127420192f70411b10370b10253560b31b300b05b00598703f4ba0214ab0110af0017f00009db0ee00030005c0190982a40202a30bc2ab04d0090142a90472a704454304515a00e15905740007f5f80e315708815508415306e2ad01d15d00d0070079330197490e23f303e3f502b3fa0293f90502040091ff07760a07675b02f4670e74550e11ad16f6f516e05600605905f70708a6f60ea20301c45704a20101f2fc0405f201e74b0395fb01a5f105c5ed0275eb0532f70410ac0021b10370ab0152070171fd0900b10251fb04b3560b305b00598703f4ba0214ab0114a807e4a20044a102c49d01049b0032090080af0017f00009db0ee00074230005c0190570020160050e969b0e82aa0202a709b2a50972a30bb54b0a12a90580090142ad01d0070075430680009324013fb3f21590570e01a800c1af08b1ab0545aa09345a00f74e0245ff02d4070b72a30ba15306e3f502b412,
0x10621a60072070171fd0900b10251fb04b3560b305b00598703f4ae00a4ab0114a200449d01049b0032090087f00009db0ee0002040ad0080535ea03e2040091ff05d5fe02474f00f45b0ef20301c20101f44904e5f201e5fb01a73d0360ac0020ab01574301244f02a05600605d0592f70411b117859f0485970621a60072070171fd0900b10251fb04b3560b305b00598703f4ae00a4ab0114a200449d01049b0032090080af0017f00009db0ee0003f305800b0541aa00c5aa0931af0b21ad0741a90851b102e45a00f74e03859e02a05600605d03744e0127420150aa0020ad0180590073000190b10253560b31b300b05b00598703f4ae00a4a20040af0017f00009db0ee0001a600707a44701b73b0ed5ea03e2040312010566e607b5f20323f20075fc0460aa0020ad0183000190b10253560b34ac0134a200449b0030af0017f00009db0ee0001a60590070e615400e55417715b0446a50be2a60202ab0e82a91762a517569a0e90040161570790030b654b0b715306e1590572a30f44120a340602d3f50b43fa02940007f40403360a0ca5fe0a25f80c944706f5970920090142040312010565fc0465f20320aa0021b102e0ad01805d0376e70ec5430452ad01d15d00d0070079330223000190b102598703f4ba0214ae00a4ac0134a807e4a20040af0017f00009db0ee0003f21a60590070781ae00c1ab04c5a802840502b4060616fa0391ad06b1a90513f90503f70734030893f50b405800605702720402f3f30405ab0305f105c5ef0431b102e44701b05d0375fb01a73b0233000193560b31b300b05b00598703f4ab0114a102c49f01849b0037f00009db0ee0001a60ad01802b1550a80070079330223000190004074054023f83f63f43f202b03545905e74c0286f90605fd0333000193560b34ac0137f00009db0ee0005a84042050ad05902804945a00f74e0245ff02d4071743000193560b34ae00a7f00009db0ee0006fa5aa2050ad0590390941ac00c1a90655a709559b06645704a44b03d74b03973f0301af08b0580060570271b102e3f304020402f05d0371ab0543000193560b31b300b05b00598703f4ab01149f0187f00009db0ee0005ab1a60ad03007555604f15200e15b04715905800204d2a809915707c3fb0422a50f50090142a30f454304515d00d9330223000190004074054023f63f43f215402b02b3f40423fa0525ed0274060551550a840405a4030893f90503f70735fb01a5f105c5ef0430070079330223000194ab0114a102c49f01849d0107f00009db0ee0003f22050ad05702707245803574c0285fd0336f90603000193560b34ac0137f00009db0ee0004042050ad05705a0526ef0eb44e01274201e5f30293000193560b34a20047f00009db0ee0003fa2050ad05705205b45a00f74e0245ff02d6fb0613000193560b34ae00a7f00009db0ee0004062050ad05705504d15707c0030b62a50f500901415306e2a30f454304515d00d9330223000190004074054023fb3f63f43f215404202f1fe00920301c5f201e74301244f02a59f0741ac00c1af0781ab04c5a80551a90f005600605904245803574c0285fd03120101f44b03d1b102e5fb01a73f03005d0373000192070171fd0900b10251fb04b3560b31b300b05b00598703f4ac0134ab0114a200449f0182090087f00009db0ee0002041a60ad02f00e15b0471590582a80993fb0b615307555604f00204d1550a83f908f15707c2a50f52a30f44060614040606fa0496f805e5ab0545a904c1aa00c1af0426ed08c44d06940308e3f708d45a00f74e0245ff1737410836f705f6eb07144e01274201e5f301c2020091ff02f4580351ad09474c0281a90655a70955fd03159b0663f50b40090141b102e45704a20101f44b03d44701b3f304005d03774b0395fb01a73f03073b02354304515d00d0070079330223000192070171fd0900b10251fb04b3560b31b300b98703f4ae00a4ac0134ab0114a20044a102c49f01849b0032090087f00009db0ee0002041a60ad05904200e15b0471590582a80993fb0b615307555604f00204d15707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb0710580060570555ab,
0x103e3f20ec5eb0ed0aa0026e606f73a01b0ad0364460bf73c04e4480640580042040085980635970621a60073000190b10253560b349d01049b0030af0017f00009db0ee00000000605d02605702744701b73b0233f300b0ac0020ab0042040085970621a60070b10253560b305b00598703f49b0030af0017f00009db0ee00005800403c05c00605702a45003b44e01274403a7420155a008259f0481a60073560b305b00598703f4a40344a20047f00009db0ee0000ab0580040312010915fc04673c04e44806405800605d03c05702a45003b44e01274403a7420150aa0020ad0085a008259f0485980631a60070b10253560b305b00598703f4ac0134a40344a20040af0017f00009db0ee00020400805d1fe0095fe02420301c74f00f20101f5f201e45b0ef5fb01a74301244f02a05600605906405d02644904e44701b73d03673b02359f048598063597]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294967024 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294967024) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294967024 12 c_Sw_m5s3_4294967024 (by decide +kernel)

theorem lb_m5s3_4294967024 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294967024 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294967024 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294967024

def f_2 (x : Fin 5 → Bool) : Bool := (4294961856 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294961856

def f_3 (x : Fin 5 → Bool) : Bool := (4294965952 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294965952

def f_1 (x : Fin 6 → Bool) : Bool := (18446744073689427968 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294966784

def f_6 (x : Fin 5 → Bool) : Bool := (4294967024 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294967024

def f_4 (x : Fin 6 → Bool) : Bool := (18446744073692704768 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨3, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨3, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨3, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨3, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨3, by omega⟩ ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463373196728268226560 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨1, by omega⟩ ⟨(fun k : Fin 6 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98868__k8

theorem PEqualNP.Outside.V_meta_98868__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463373196728268226560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463373196728268226560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98868__k8.upper, PEqualNP.Outside.V_meta_98868__k8.lower_0⟩
