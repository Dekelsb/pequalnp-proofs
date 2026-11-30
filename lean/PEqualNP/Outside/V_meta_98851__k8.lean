import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98851__k8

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

def f_m5s3_4294766592 (x : Fin 5 → Bool) : Bool := (4294766592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294766592 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c3ddecf57a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e8000000000000000000000000000000000000000000000028e22590024e000000000000000000b3548000000000000000000007400000000000000000000000000000000000000000000000000006e000044ce200004b0011500000000000000000000000000000000012b00000000000000000000000000000000000000000000000000000000000000000000000000000000000450000000000000056801fafc7dc440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000730000000000000000000000000000000000000000000000000000000000000000000000001c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000000000000000000000000000004c01058200000000000000000000000000000000001c002140000000000000000000000000000000000000000000000000000000000000008c00000000000001ce000007a06000040a02000000098000000000000000000000000000000000000000000000000000000000000000009680001090000000000000000000000000000000000000000000000000000000000000000000000000000000005700000008400000000000000000000000000000000003480000000041c00000000156000000000008300000e22286454291409c4c0075000000000000000000000000000000000000000000000000000000000000000000000000000b6849aa0d04000000000000000000000000000000000000000000000008cc880000000000000000000000000000000000000000000000000000000000000000117000000000000000000000000000000000136000010c00000000000000000000000012e0000000000000000000000000000000000000000000000000000000000000000000002680042adc88000000000000000000000000000000000000000000000000000000000000000930000000000000000000000000000000000000000000000000000000000000000000000003580000000000000000000000000000000000046c000000000000000001480000490b4592c15cac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097a600000000000000000000000000000000000000000000000000001bc000000000000000002012855448e600000000000000000000000000000000000000000000000000000000003fc000087800a4007d1246a0000000004d35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000c66244bf8c07f0c048380e040142207,
0x10000000000000000000000000000000000000000000000000000000000000000000000000028630000000000000000000000000000f300000014b53000000000000000000000000000000a296000000000000000000000000000000000000000000000000000000000000000000027400003c800e9005245a0000000000000000000000000000000000000000000000000000000000000000000000009400000000000000000000000000000000000000000000000000000000000000000000000000000006d000000000000000000000000000000000000004700000000000000000014a0000000002f66000000000001c20000000013d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000262000000000000000000000000000000000000000000000000000000000000000000026c00000029e4c000000000000000000004700000b60000000a892800000000000000000000000000000720000000000000000000000000000000000000000000000000234000000000000000001f200001200000001a0e0000000000004ca480000000000000000000000000000000000000000000000000000025c000000000000000000000000000000000000000000000000000000000000000000000000000000000af0000000000000000000000000000000000008b0000000000000000002b00000000000034668c80000001851000004f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d800000000000000000000000000000000000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000004f0000000d86b0000000000000000000000000000006c0000001ba0000000000000000000000000000000000000000000000000000000000000000000000000000000002300001b80000351a400000000000000000000000000000000000000000000000000000000000000000000013c000000000d700000000000000000000000000000000000000000000000000000000000000000000000000000d8000000000006a80000000000000000000000000000234000000000000034c00005180000000000000006880042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009080000000000000000000000000000000000000000000000000000000000000048000a20047e3c00000000000000000000a3000005e4380000000000000000000000003b8017000000000000000000000000000000000000000000000000000000000000000000a2d28ba00001718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a250000000000000000000000000000000000000000be5faf40000000000000000000000000000000000000000000000000000000000004dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca330000000000000000000000000ee763b5def000000012a1897dbc0000000000000000000040b7dc07d3e1e8f2000000000000000000000000000000000000000000000000000000000000000421f0fc80411ec8e833fa1d0a72bb5d2e690000000000f10000000000000252745899e1cb42719a1a3b32c30010b88369b2db0100000c8121f83604000018e170684000006503c1206000019601004ec00000000000000000000000000000000000000000010c000000000000000000000000000000000000dc00000000000000000000000000000000000000000000000000002a0000000000000000000000000000b000000000000000000000003a000000000000000000000000000000000114000000000c60500000c50000094000000000000000000000000000000000060000031000000000000000000000000000000000000058000030c000000000002b0000184250000182036733da0000000000000000278000000000000000000000000000000000000000000000000000000000000000e300000000000000ea00000000000000000000000000000000000000000000000004c800000000134000000000000000000000000000000000000000000000000000000000000000000027c00000000034000000000000000000000000000b500000003c0a00000000000000000000000000000100912800000000000000000000000000000000000000000000000000000000000000022dc800001e000000007c5c0000000000025800000000000000000000000000000000000000000000000000000000aa9000000000000000000000000000000000000000000000000000000000000000000000000000000a88f9c00000000000000000000000000000000003d91c00000000000000014cc80000000000c6480040460000000eb0000000000000000000000000000000000000000000000000000000000000000000000000000000bc000000000740000133000000000000000000000000000000000000000000000000000000004752a00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294766592 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294766592

def c_Sw_m5s3_4294766592 : List ℕ := [0x106440904b3f706860104a5ef0460ac0040ab02d60301d40b0266a81146961130b100b5eb0183f302515d00800700593300120401a4b20094b104949f02a49b0020af0037f00009db0c00002a502600715504815303455a0470040060030676ab1120090335430c315b0661590651570643f302515d00800700593300120401a00040b2a502611115400715305e56708d41601260e0130aa0040b10320080060050310030876931105430c315b0661590651570642a40602a301b0ad0455ea04415d00800700593300120401a4be00a49b0020af0037f00009db0c00003f302508b60408a40d08c0aa0040b103200810f55c10e15200715b10d15910c15710b15510a15d00893300120401a4b40890af0037f00009db0c00002a30ac01b01b2070792030292010281ff0271fd0261fb0255ea00b0b008049b00220901a7f00009db0c000020401a10920201b2011081ff1071fd1061fb10560b0905fb08f5f308e5ef0465ed0630ac0040ab0c12070803560784bb01c4ab02f4a302b49f02a49d02420901a0af0037f00009db0c00002040b008010420001b1ff1032031021fd1011fb10060e01360202d4be00a4b200920901a7f00009db0c00002062040ab0c10ff56708d41601260e0130aa0040b103200800600503154306215a0c11590c40030606930c20ad0452ad00e0070055ea0449330014be00a49b0020af0037f00009db0c00003f32a42a22050600fe55d08c40c08b60408a0aa0040b10320080060ad0450070050050310030605ea0449330015430614b408949b0020af0037f00009db0c00006923f32051590c40c140a01d60202d0aa0040b10320080060050315430881560c40030606930c20ad0452ad00e15d0080070055ea0449330014b200949b0020af0037f00009db0c00003f32a42a220515a1580c100715305e1550300080060050310030876930c25430c32ad00e15d0080070050009323f32a42a215a1581560c40fd15400715305f00054315c15a1581560c30fc2aa0112a90fb2a70fa0006932ac2a42a20c20f955b0f815600715503015305e00040b2a42a215c15a1580090c10f72aa0112a90f62a70f52a50f42a30f30006d02ac07e0172fd05d2fb08670a0f22ff05c2f905b6fe0f12f70f005801005702c5bb0855af04330301605b00f98702300046b45f3001a705c07d0ef1a600d1a90ee1af0ed1ab0ec1ad0eb1b300c9870230002fe2fc2fa2f82f61b005d07c0ea5d40e905c0419870230004854313011b107b0173010412f90402fb03f2fd03e2ff03d2f703c1b000d1ab0845af0e81af05a1ad0831a90821a70815cd0e745f0e647d0e505801005707905d0e46030e36210e24460e10b00803560783030161b300c05b00f9870234d00424b20097f00009db0c00005eb2070790173010412f90402fb03f2fd03e2ff03d2f703c1b000d1af0591ad0581ab0571a90561a70555960e03030161b300c98702300044705c05707907e34d07934f07b35107c3530df3550de34b0782060dd98702335907d9db0c000035607801b2030292010281ff0271fd0261fb0255ea00b0b00040ad07f75a0dc0ab01e7530db35207e3550da3510c434f0c334d0c234b0c13570d92070d82050019320234bb01c4b200949b00235907d20901a0af0037f00009db0c000098702301b2030292010281ff0271fd0261fb0255ea00b0b00040ab03b75f0d70ad05474a0d620500193202320707c4be00a4ab02f49b00220901a0af0037f00009db0c00009873510c401b2030292010281ff0271fd0261fb0255ea00b0b00040ab03b75f0d50ad0537420d420500193202320707b4be00a4a302b49b00220901a0af0037f00009db0c000098734f0c301b2030292010281ff0271fd0261fb0255ea00b0b00040ab01e7530d30ad07a73e0d22050019320232070794b200949f02a49b00220901a0af0037f00009db0c000098734d0c201b2030292010281ff0271fd0261fb0255ea00b0b00040ab01e7530d10ad05273c0d02050019320232070784b200949d02449b00220901a0af0037f00009db0c000098734b0c10cf7ed0ce7ef0cd3f20cc4460cb0060ca05a0c97f100249a0c89320239860c70ae0c67f30c57eb0c47e90c37e70c27e50c17e30c00009db0c0,
0x12a50260b100b5eb0183f30252ad00e00700593300120401a35607805b00f9870234c20144be00a4bb01c4b200949b0020af0037f00009db0c00001b01570ac05c0331382fc0172fb0ba2f90b92f70b81ac00d1ab06a59f06c44f06b7431375f20ad1af0963fa0ae1a91365b709554a0af3010762ff0b770705046703575b04f60a0374120380040060030326b203905801041a0154160122aa01105702f61201960e0132a301b0aa0042a703a2a90210090302a50260b100b5eb0183f30252ad00e00700593300120401a3560783030161b300c05b00f9870234c20144be00a4bb01c4a302b49b0020af0037f00009db0c00001b01a61570ac05c0331351ac00d1ab1341af1335ba0a55cc1321a90b65ae02c47c07546a04e45e02277007475e03b75201e3560781b300c9870234d00424be00a4b20097f00009db0c00001b01a60ab05702f09757209b1540071530724220715660b561a09915b0b06c309c6b70a800400600303241a01541601261201960e01315904d15703a00903015d00800700593300120401a4ca06d4c20144be00a7f00009db0c00002a70ab02706e1540071570a956a09a1530725660b500400600303241a01541601261201960e0130aa0040ad02715b0731590b36bb0216b70b20090300b100b5eb0183f302515d00800700593300120401a4c20144be00a49b0020af0037f00009db0c00002a902113161b07142313076b12f57312e47702715600715504c15306946a04e75e0b460f0124170a755909141b0a600200600512d40904b40312c6a812b6a212a60104a5fb08f1b102844702015b0731590b36bb0216b70b273b01f00903015d00800700593300120401a3560784ca06d4be00a4b10494ab02f49b0027f00009db0c00002a90ad02706115800715305f1550301571292a70b115b0736bb0212a80445420332a50263f302515d00893300120401a0000090300410040060090442a902100700593300120401a0006bb0ad00204106215a00715708815906115305f1550305420332a50263f302515d00893300120401a0002a800904400715504c15306955909815b0b015904d2a60112ab0396b303841303760b0901570af54b0ae3fb0ad5f308e2a30ac6950ab40904b3f50aa2a902160104a5ed0632a50262ad00e15d00893300120401a4bb01c4b10494a302b49d0247f00009db0c00006bb0ad00504112800903354306215a0071591272aa0112a312615506e56a1251570a91530725661242a70a82a90216b60a76ba0a62a50263f30252ad00e15d00893300120401a00041b4170030320935a609245709d1ac02974b0541b102844702073b01f3560784ab02f49b0027f00009db0c00001aa1a60ad05902904105d02e5971233000172f703c2f90402fb03f2fd03e2ff03d3f30253030169870230004461b102800d1af0591ad0581a90561a705559602e05c0271ab02844702073b01f3560781b300c98702349b0027f00009db0c000047746b41a1b00ad0270855ba0a50560100590a45980a31a60274490a273d05235607805b00f98702349d0247f00009db0c000047746b41a1b00ad05c0271221ae00d1a91212fe0172fb12030111f2f911e2f711d5c609471611c2fd0a170e0a00560100590291ad02746e09f76209e45709d6130151ab02874b05420401a3560783030161b300c05b00f9870234c20144ab02f7f00009db0c000047741a1b01a60ad05c0270112a709c2a90216c209b6ba09a42207141a01561a0996120190aa0040ad04a2ab0362a307060004b6aa04740809800400600306f00903057309756b06e55b04855804c2a50260b100b5eb0183f30252ad00e00700593300120401a4ca06d4c20144b104949b0020af0037f00009db0c000040b3f615503111b59a11a44b1191a800d1af0965b709546703575b07f73f07a3560781b300c9870234bb01c49f02a7f00009db0c00001b01ac1aa1a60ad0590291185c609405601005906c05d02e44f06b44702074305373b01f59e06a59705735607805b00f9870234a302b49b0027f00009db0c00004771ab0ad0281175bf1160560100590935a609205b00f98702300046f4561ad05c02700715504c1530695590910020060090335430c300511515b066159065157,
0x103241a01541601261209e60e0b476309f75f04e46f0a046b14a70f0a170b05d2fc0172fb0053011492ff05c2f905b2f70bf6fe14805601005900645e02275207760301d40b00100200405d02e59703b1b102844702073b01f0ac00320401a35607830301605b00f9870234c20144be00a4b200949b0027f00009db0c000000003d1ab1471a90b65ae02c05601005900645e02275207760301d40b0011a700505d02e59703b1b102844702073b01f0ac00320401a35607805b00f9870234b200949b0027f00009db0c00002fb00506a1aa02959f06c1a700544f06b7430530ac0033560784a302b7f00009db0c000005900600715904d15703a2a60112ab0362a307015b0511530346aa06755a06f1550310020043f70685ef0460ac0032a90210090302a50262ad00e15d00893300120401a49f02a7f00009db0c000040b00100715904d15703a2a60112ab0362a307015b0511530346aa06755a06f15503140a01d60207775302245f02c0560100590a45af0435980a300200405d02e59703b1b10283f70684490a24470205ef04673d05273b01f0ac0032a90210090302a50262ad00e15d00893300120401a35607805b00f9870234b200949f02a49d02449b0027f00009db0c00001a70050ac2a20112ab1462a70b16950ab6bb0410040063f50aa5ed0630ac0032a90210090302a50262ad00e00700593300120401a49d0247f00009db0c000000200402f1a70435ae02c05601005905046703575b04f70607660a03705d07c4120382fb0866b20392fd05d70a1452ff05c2f905b2f70bf6fe1442aa0112a70271b103c00400600303241a01561201941601260e01345e02275201e40a01d60202d30000c2a301b0aa0042a90210090302a50260b100b5eb0183f30252ad00e00700593300120401a35607805b00f9870234c20144be00a4bb01c4b200949b0020af0037f00009db0c00000ac00305a1ae00d5cd0bb1ad14305c0100590507060b72fe0172f90402f703f2fb03d1a90be1ab0bd05702f1a70bc15800715504847c07515b05115303455a0471570337700742fd03e46703575b04f60a0374120380040066b20396ab0360030322aa01141a01541601240a01d2a70271b103c61201960e01360202d2a301b0aa0042a90210090302a50260b100b5eb0183f30252ad00e15d00800700593300120401a3560783030161b300c05b00f9870234d00424c20144be00a4bb01c4b200949b0020af0037f00009db0c00003000ac00c1421ae00d1ad0b91b300c9870230002f91b01aa1a81a60401411ae00d1ad0b81b300c9870230002f71b01aa1a81a603f1401ae00d1ad13f1a90be1ab0bd1a70bc15800715b05115504815303455a0470040066ab0360030322aa01115703341a01541601240a01d2a70271b103c61201960e01360202d2a301b0aa0042a90210090302a50260b100b5eb0183f30252ad00e15d00800700593300120401a1b300c9870234c20144be00a4b200949b0020af0037f00009db0c00003002fd0ac03e13e1ae00d1ad0ba1b300c9870230002fb1b01aa1a81a603d13d48507b43013c77813b3000172f703c2f90402fb03f2fd03e2ff03d00400600303241a01541601261201960e0130090306d007e2ad00e00700593300120401a3560783030169870234d813a4c20144be00a7f00009db0c00001b10ab03c0841aa00d1ad0831a90821a70815af1391af05a5cd0bb05c03347c07545e02277007475201e0aa0040b100b5eb0183f302520401a3560781b300c9870234d00424b200949b0020af0037f00009db0c00001b01570ac0330591ae00d1ad0581ab0571a90561a70551b300c9870230005971b003b07d46a04e75e03b30107670705005801005702c5af0431a603346703575b04f60a0374120380040060030326b203941a01541601245e0222aa01161201960e01375201e2a301b0aa0042a703a2a9021009030]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294766592 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294766592) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294766592 12 c_Sw_m5s3_4294766592 (by decide +kernel)

theorem lb_m5s3_4294766592 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294766592 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294766592 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294766592

def f_m5s3_4294897664 (x : Fin 5 → Bool) : Bool := (4294897664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294897664 : List ℕ := [0x100000000000000000068ab00000408015a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152aa000000000229880000001700000000000000000000000000000000000000000000000000000d400004caa000000000133000000000000000000000000000000000000000000000000000000000000000000000000000010e00a20000000000000000000000000000000000000000000000000000000023d1d8e4bc0000000000000000000000000020600000000000000000000820000000000000000000000000000000000000000000828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000000ac000000000000083800001a004964800000000000400025400000000000000000000000000000000000000000000000000000000000000000000000000000020c009f05e46000048a4200000007a000000001290000000000000000000000000000000000000000000000000000003f8000128000000000000000000000000000000000000000000000000000000000005800000024e009300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb2c8206e361a8d0660000000000000000000000000000000001aa000000000000035a24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000001379d4422a0000001340045a780000000016400000000000000000000000000000000000000000000000000000000000000000ae801b07014274b0000000000b1004e6920000000000000000000000000014d0000000000000001360000000000000000000000000000000000000000000000000000001f0016000000000000000000000000000000000000000000000000000000000000000000000000000004ecaa544a94d280000000000000000000000000000000000000000000000000000000000002b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cc4c80090000d86896800000000000000000000000000000000000000000000000000000002a31f8db0cb8000000001452580000000000000000000000000000000b600000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000eaa51e28d44930c8a84e10088101a0a,
0x10000000000000000d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000001164bc2400005552000004fc3e1c005da300000000017eaf00000000000000000000000000000000000000000000000000000000000000000000420000270010d0010052000000000002f00000000000000000000000000000000000000000000000000000000175380000000000000000000000000000000000000000000000000000000018c7f4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000002572000000000001f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800000c800000000027a980000358000000001400000000016e00000000000000000000000000000000000000000000000000000000000000000000014000001f000000031c940000000013432cd400000000000000000000000000000000000000000000000000000000b500000000000000000000000000000000000000000000000002b00000218d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137291c0000001d148000000000000000000000000000cf00000000000000000000338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d000000000000000000000c40000003c1dc0000000c20000001ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000b00001e800003b1d4002e80000000000000eb0000000000000000000000000000000000000000000000000098000000000ef00000000000000000000000000000000000000000000000000000010000000000001da00748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e000000000000000000000000000000000000000000000008880000000000000000000000000000000000000000000056c00990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001188ba600000685713646390000000004fcc4000051e8c0000000000000000000000000000000000000000000000000000000046d046000001148800004f00000005000000000000000000000000000000000000000000ab4f400ae000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029cbea52d00000000000000000029e00000000000000000000000000000000000000002f584840000000000000000000000000000000000000000000000000000000000000c14180000000000000000000000000000000000000000000000000000000000005980000000000000000000000000000000000000000000000000000000000007e120000000000000000000000000450e313218ec00000000142737b0000000000000000000012cf77c245208f47000000000000000000000000000000000000000000000000000000000000000158ae381c90874ab3017cfc7d449990a8200508011a8c8000000000000000a9ae6aa7a963198a7954530f0a754cae5cf278bcc0a000038064921300c00006f8601e0c00001c41c09024000071804000000000006f0000000003700000000000000000000000fa0000000000000000000000000000000000000000000000000000c9000000000000000000000000000000000000000000000000000000000000000000900000000000000070000000000005e000000000000000000000000000000000000000000000de0380000dd0000044000000000000000000000000000000000046000037000000000000000000000000005800000000000000036c000000000000000001b40000001b2027339dd0000000000000000000007e80000000000000cc003f800000000000006580000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001940000000000000000000000000000000000000000000000000000000000000000000000000000000000081000004e0000000003dc0400005e00000001706c000000000a477a58000000000000000000000000000000000000000000000000000000000000000020000000740000000502a0000000006d24b000000000000000000000000000000000000000000000000000000008276ab8000000000000000000000000000000000000000000000000000000b4b651000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006708003c5a0000000000000000000000000000000000008500000006900000000000216000034c000000000000000000000000000010c000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294897664 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294897664

def c_Sw_m5s3_4294897664 : List ℕ := [0x102149b0010af0027f00009db0d80002a50331316aa07b00400900304955b05b1520101550a80090125430d915b0791590781570773f303215d01100700893300420402500040b2a503313056712f15401015307241602a60e07a0aa0030b10470080090050460030a369312e5430d915b0791590781570772a40732a30260ad0595ea05815d0110070089330042040254be02349b0010af0027f00009db0d80003f30320a541401960c01a0aa0030b104700812d56412c15201015b12b15512a1590a71570a615d0119330042040254bc00d0af0027f00009db0d80002a30ac02602620708e2030362010351ff0341fd0331fb0325ea0050b009249b0012090257f00009db0d80002040251292020261fd1282011271ff1261fb12560b0766010485fb0755f505a0ac0030ab09220709535608d4bb02e4b10214ab0224a50152090250af0027f00009db0d80002040b00921242000261ff1232031221fd1211fb12060c01a6020144bc00d4b20062090257f00009db0d80002062040ab09211f5650a541401960c01a0aa0030b104700800900504654307415a09215909f00307369309b0ad0592ad01b0070085ea0589330044bc00d49b0010af0027f00009db0d80003f32a42a220507309f55a11e40a0166020140aa0030b10470080090ad0590070080050460030735ea0589330045430a44b200649b0010af0027f00009db0d80006923f320515909f09240a0166020140aa0030b104700800900504654303b1560a000307369309b0ad0592ad01b15d0110070085ea0589330044b200649b0010af0027f00009db0d80003f32a42a220515a1580920a01540101530720080090050460030a369309b5430d92ad01b15d0110070080009323f32a42a215a1581560a00101550a21530a100054315c15a1581560d911d2aa0292a911c2a711b0006932ac2a42a209b11a1560101530721550a055b09f00040b2a42a215c15a15800909209b6ff02f2fe0182f91192f71182fd0452fb07170809e05800c0570285b909d5af09c30301705b00b98703100046945f3001a905c0911172fc0182fb11670a1155bb1142ff02f2f90442f70436fe09b05800c0570285af05730301705b00b98703100046b45f3001a705c0901131ae00f1ab1121a703a1ad0701a90421b300e9870310002fe2fc2fa2f82f61b005d08f0182f70393010551b000f1a71112fb1101a910f2ff09a70910e1af0995b910d1ad06f1ab0275af10c2fd09871d10b5d110a7231095bb1082f909770b09646b10746910645f10547d10448110348310205800c05708e60f10160d1006030ff6210fe6250fd6270fc05d0fb4460fa0b009535608d3030171b300e05b00b9870314d606e4d406d4d00f94be0234bc00d4b20067f00009db0d80005eb20708e0182f70392f90412fb0382fd0372ff0563010551b000f1af0541ad0531ab0941a90521a70935960f83030171b300e98703100044705c05708e09234f08f3510903530f73550f634d08e34b08d2060f59870313590919db0d800035608d0262030362010351ff0341fd0331fb0325ea0050b00030ad05175a0f40ab0137530f33520923550f23510dc34f0db34d0da34b0d93570f12070f02050049320314bb02e4b200649b0013590912090250af0027f00009db0d80009870310262030362010351ff0341fd0331fb0325ea0050b00030ab02d75d0ef0ad04074a0ee2050049320312070904bc00d4ab02249b0012090250af0027f00009db0d80009873510dc0262030362010351ff0341fd0331fb0325ea0050b00030ab02d75d0ed0ad02c7440ec20500493203120708f4bc00d4a501549b0012090250af0027f00009db0d800098734f0db0262030362010351ff0341fd0331fb0325ea0050b00030ab0137530eb0ad06c7500ea20500493203120708e4b20064b102149b0012090250af0027f00009db0d800098734d0da0262030362010351ff0341fd0331fb0325ea0050b00030ab0137530e90ad02c7440e820500493203120708d4b20064a501549b0012090250af0027f00009db0d800098734b0d90e77ed0e67ef0e53f20e44460e30060e205a0e17f100149a0e09320319860df0ae0de7f30dd7eb0dc7e90db7e70da7e50d97e30d80009db0d8,
0x101c73b01d0ac0032f90362f70590ab0141b10371af05f0b10055eb0073f303220402535608d1b300e9870314b200649b0010af0027f00009db0d80006022fd0350d915703b54201200800900306c41602a60e04d75f04c41401946b04615b0bd1590bc60c0bb1aa00f75d0301a70574690ba5ae02805600c0590b96f60ad1a903545e00a45704b00504875201c74b0400ac0033010580ab0141b10371af05f7090451ad0880b10055eb0073f303215d01100700893300420402535608d1b300e05b00b9870314be0234bc00d4b20064ab02249b0010af0027f00009db0d80006022fd05c03514415401015b0b82a80292a31432ab0b76b30b641307f60b07615304a55906440903c6010481590b55530b440307e5fb0751570872a708654d06869d0853fd02b5f505a2a50332ad01b15d0119330042040254bb02e4b10214ab0224a50157f00009db0d80000ad00504801015506715706615306356404f56604e15d01193300420402500041741515a15800306c1425a003d1aa00f1a70575ae02805600c1a903505d05205906245e00a45101f75201c74502c0ac0030ab0141b10381af05e1ad0656f00800b10055eb0073f303220402535608d1b300e05b00b9870314b20064a501549b0010af0027f00009db0d80006022fb0520205ae02745e00a1aa00f75201c1a703a1a90420ac0032f70592f90360ab0141b10381af05e1ad0650b10055eb0073f303220402535608d1b300e9870314b200649b0010af0027f00009db0d80006022fb05d0520521a800f5960241a703a05c00c05909646b0361ab14170a09705703f45e00a44701e75201c73b01d0ac0033010582f70590ab0141b10411af07d1ad0846ff0440b10055eb0073f303220402535608d1b300e05b00b9870314b200649b0010af0027f00009db0d80006022f903600900304e00506400901256706355804a41602a5430d915201060e04d15b0b31590831570821550b275f04c1a600f46b0361a90521ab0275960245af02005c00c0590626f00ac05703f45e00a40903c45101f44701e75201c60104874502c73b01d0ac0033010580ab0141b10391af07c1ad0816ff0430b10055eb0073f303215d01100700893300420402535608d1b300e05b00b9870314be0234b20064b10214a501549b0010af0027f00009db0d80006022f705900f1af0b11ad0b01ab03d1a70af5b70ae5ad05d5a103e05800c05703f6ff1401a903505d08f2f913f2ff06170713e45d05c75106c40b13d2fd0ad6f713c6fd13b2fb0802f70ac6f10ab1b104745e00a46706041307f40903c40307e45101f3fd02b44701e75201c75b05160b0766010485fb07574502c5f505a73b01d0ac0030ab0140b10055eb0073f303220402535608d1b300e05b00b9870314bb02e4b20064b10214ab0224a501549b0010af0027f00009db0d800060230105813a59602405c0553000182f70392f90412fb0382fd0372ff0563f30323030179870310004461b10470182f70392f90412fb0382fd0372ff0561b003630301798703100060246b3001aa0360a95bb13905600c05d02459709405903e45101f44701e74502c73b01d5a003d35608d05b00b9870314a501549b0017f00009db0d800046b1ab0ad0460931a600f1af0541ad0531a905259602405c03644701e73b01d0ac0030ab0140b10055eb0073f303220402535608d1b300e9870314b200649b0010af0027f00009db0d800060246b3001b01aa0360182ff0aa2fd05f2fb05e2f907d2f707c1ae00f1a70901ad03445e00a45704b75201c74b0400ac0030ab0141a90350b10055eb0073f303220402535608d3030171b300e9870314b20064ab02249b0010af0027f00009db0d800060246b3001b01aa05c03609c5ae02805600c05905d5ac13845e00a45d05c75201c75106c0ac0030ab0140b10055eb0073f303220402535608d05b00b9870314b20064b102149b0010af0027f00009db0d80006021a905c03513705800c0570a95bb1365a613505b00b98703100046b4561ad05c03413455804a1520101550a80020090051330090125430d915b07915907815707740903c6010480ac0030ab01460301640b0336a81320b10055eb0073f303215d0110070089330042040254b20064b1,
0x149b0010af0027f00009db0d80003001b01aa01003a15b0745420120080103f30320003001b01aa1560100101530631550675660c756406a15b1546b71536b50c341602a60e07a2a601b15903641401960c01a0aa0030ad0480040090030210b10055eb0073f303215d0110070089330042040254be0234bc00d49b0010af0027f00009db0d80003001b01aa1560080100292ab1522a90b82a302615a03c0ad0480040090030212a50332ad01b0070089330042040250002a615815600801b1516b60c756706315201015506756406a6b50892a80292ab0696aa07b55b04241602a41401960e07a60c01a2a30260aa0030ad04840a0166020142a50330b10055eb0073f30322ad01b15d0119330042040254be0234bc00d49b0010af0027f00009db0d80002a615a15815600503c0882fc01805d0202fb0652f90842f70815ae06f1ac00f1a90c11a708345e00a7520131af0350aa0032ff01c0ad0480b10055eb0073f303293300420402535608d3030171b300e9870314b200649b0010af0027f00009db0d80003001b01aa15900503605f2fc0182fb05e2f907d2f707c3030179870310003002fe1af0350c52a80292a70c400901215804254303a15b1502a314f55a0492ab0696aa0c640a0166020142a50333f30322ad01b93300420402500015600302114e0040090030c66ab0692aa0292a30a72a90c52a70c415802115703c00901254303a15b14d5ac0b05a814c1ac00f1af0aa1a90361a703505d01c7060616ff02f40a0166020142a50333f30322ad01b0070089330042040251b300e9870310003002ff1b01aa01c03446a04c45704b75e04d74b0400ac0030ab01a60f02a60d01941704e41504f00200900503c2a714b2a30a656706656506b0b10055eb0073f303200700893300420402535608d4be0234bc00d4ab02249b0010af0027f00009db0d80007076fe1ad15705c00803c07f60b14a4120b675a0604660be6b20b705800c05703f2aa0292a90896b406a41401945e00a60c01a7520130aa0030ad0482a50330b10055eb0073f30322ad01b93300420402535608d05b00b9870314bc00d4bb02e4b200649b0010af0027f00009db0d80007076fe5642a62a205c00503c0292a90892a70c36b406a56506715401015304a55906440903c6010bf75005c45c05d05800c05703f41401945e00a60c01a7520132ab0692a30260aa0036aa07b0ad04800400900901200304954303a55b04240a0166020142a50330b10055eb0073f30322ad01b15d01100700893300420402535608d05b00b9870314bc00d4b20064b102149b0010af0027f00009db0d80006fe5ad5a915a15815605c0210c215401015305b15d01193300420402500055b15a1581560420a41580101550a21530a115703b15d01193300420402500054315a03a0101550c215305b55a0490020090090125430d90050480ac0030ab03615b1491590c11570c040a0166020140b10055eb0073f303215d01100700893300420402549b0010af0027f00009db0d80003001b01a905c03609146803045e00a75c02d75201335608d4bc00d4b20067f00009db0d80003001a90ab05c03600c05905d05702845d05c45e00a7510bf75201360003c0aa0034080640ad04800400900304955b05b55804a0090121520105430d915b0b31550b25af0575ac14815908315708240a0166020140b10055eb0073f303215d01100700893300420402535608d05b00b9870314b20064b102149b0010af0027f00009db0d80003001b01a705c0351475b809946803075c02d0aa0030ad01d73a01e4460245970541ae00f1a90421a703a1ad0702f91462f71452fd04570809a7060610b10055eb0073f303220402535608d1b300e9870314bc00d49b0010af0027f00009db0d80002ff1b01aa05d01c00f1ab0271af0545af0201a90421a703a1ad07059602405c00c05703f45e00a75201c0590be7060616ff02f2fe0182fb0522f90362f70593010582fd0351b104746706044701e75b05173b01d0ac0030ab0140b10055eb0073f303220402535608d3030171b300e05b00b9870314bb02e4b200649b0010af0027f00009db0d800060201400f1ab0271ad0531a90421a703a5af02059602405c03545e00a44701e752,
0x100a75201345f0200aa00305c0550ad01d30001873a01e5ae15c2f70392f90412fb0382fd0372ff0564460471b000440a0166020140b10055eb0073f303220402535608d3030179870314b200649b0010af0027f00009db0d800000000f1af0d71ad0d61a90d51a70d45ae0285c40d35d00d25d20d105600c05d08f2fd0452fb0717080cf4820ce4800cd4740cc4140197760cb7740ca7680c960c01a45e00a7520130aa0030ad0480040090090122ff02f2f90442f70430030215430246fe08c1ab01115702230001005901540a0166020140b10055eb0073f303200700893300420402535608d1b300e05b00b9870314d606e4d406d4c80c84bc00d4b200649b0010af0027f00009db0d80001b000401f4500627450506f00d05f402b3fc01b40301c0aa0030ad0480040090090120030215430243000101570220b10055eb0073f303200700893300420402535608d4a501549b0010af0027f00009db0d80001b00590150b11ae00f1a70af1a909d5b70ae5a103e5b809e1ad03405800c0570ba46a04c46803075e04d05d08f2fd0982fb08075c0bb70915b60f02a71d15a46706045704b6f10ab60d01941504f41704e42915975b05174b04045101f74502c3fd02b5f505a0020090050480ac0030ab02657915856706656506b00901254303b2ff02f2f90442f70436fe08c1ab01130001040a0166020140b10055eb0073f303200700893300420402535608d1b300e05b00b9870314be0234bc00d4bb02e4ab0224a501549b0010af0027f00009db0d80001b015702200f1af0d71ad0d61a90d51a70d45ae0285c40d35d00d25d20d105600c05906245101f7450506f00d05f402b3fc06854c08705d08f0040092fd0452fb0712ff02f2f90442f704300304f7080cf6fe08c1ab0110090124820ce4800cd4740cc41401945e00a30001056506b54303b7760cb7740ca7680c960c01a75201340a0166020143f303200700893300420402535608d1b300e05b00b9870314d606e4d406d4c80c84bc00d4b20064a50157f00009db0d80001b01570ab02601100901254303b1560263f30320003011ab0110505f402b74401f3fc01b45003e40301c05800c05708b46803075c02d5b908a05d0205ae0275a003d45e00a7520130aa0030ad0480040090090120030215430240b10055eb0073f303200700893300420402535608d05b00b9870314bc00d4b20064a501549b0010af0027f00009db0d80003011ab15602603a15b07400054315602401b1590b50091572a70865530b454d06869d0850004023fc15600501b0b945704b74b1566f61555fa07e20402535608d4ab0227f00009db0d80004033010ab05901c00c05903e05708b05d02045101f46803045e00a74505075c02d7520135f402b0aa0033fc0850ad04869c0860040092a601b00302115701100901254303a15b0bd1590bc5b908a5ae0275a003d1aa0100b10055eb0073f303200700893300420402535608d05b00b9870314bc00d4b20064a501549b0010af0027f00009db0d80003001b001005074401f5f402b45003e3fc06805800c00400905708b00304f05d02046803041401945e00a75c02d60c01a7520130aa0030ad0115b908a5ae0275a003d56706656506b54c0870b10055eb0073f303200700893300420402535608d05b00b9870314bc00d4b20064a501549b0010af0027f00009db0d80001ab15700801104646a04c75e04d60f02a41704e00200900504800700893300420402535608d4be0237f00009db0d80005661ab0ad00801102444701e73b01d0ac0030ab01375300a45f02005c0882fc0182fb0652f90842f70815ae06f5970531ac00f1af0351a70821a90c02ff01c1560100b10055eb0073f303293300420402535608d3030171b300e9870314b2006]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294897664 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294897664) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294897664 12 c_Sw_m5s3_4294897664 (by decide +kernel)

theorem lb_m5s3_4294897664 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294897664 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294897664 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294897664

def f_m5s4_4294766592 (x : Fin 5 → Bool) : Bool := (4294766592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4294766592 : List ℕ := [0x100000000000034c000007fc00664000000000000001110018903f7a09f4a8de36d240000000000bc000a800000000000000000000424160005dde63b0000000000001be00000000000000000000000000011200000b4800b44000000000000001130037600000000000000000000000e7001c8042690963a1003f8e6380000000262001cf000000000000000000000009f0015bda4000000000000000000028500000000000000000000000003981fb2400000008fc000000000000000240015c00000000008fa3d000000000000000000000000000000000000027b00000000000000000000000003942ab2000000000023c000000000000000000000000000000000000000039000000000000000000000000000038f6d00000000000000000000000003a06116815948500000013c45002fc0014000000003460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c680075c000000000000000000000000000000000000000000a0400001582275000000000000000000000000000000000000000000000000000000000000000000000000000000000001c36ac001c400c0800000000034ea00003f96b000000015e001441ad0a0807966c6300000000910008b0000000132000000008788c2f88a210022000000002290000000000000000000000000c730d00000af8000000000000c6f0c00000001c0000000000016019b00990a4460000000000000000000000000000000024700000818008140000000002e900000db8000000000000001964fc001e8000000000000001fd0000000202304000000000000000000000000000000000035e000000034800000000000016a4f800000b600000000000000000000000000000000000001fb4f400000009bc0000000001fc5e400000000015700300751172b10650cad415420015f002f6bd6f4bcef20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff24a88000000000000000000000000000000000000000000000000000000000000000000020d30a0c36400000000000000000002010027e001c91d8565505500000d49b06ba030028300000000b40000000000000000000000000000000000000000002dbb5000000000000000000003750035500077204d011c5c0000000000730000000000000d4c0049f63da0000000000000d60000036b000000000028b0b968000000000000c1d6354d970000000000003620000000000000000027d00000000000000000152002e60000000000000000000000000000000000000000000000036a00000a1db600000231d33d94a63d9e000008c22f8ba2d000000000000000000000000000000000000000000000000000000000000000000000000314000000000000000000000012c2396700000000000000000000000000000000000000000000000000003731523100000001b3001ca000ef1242d478530000000000000fb0022681df29d66a002bb00000002c600000002dab4c000000000000002330000064d920f1220000098000001d0001f5674003cc000000000000002ed00000aded9002ec00000000d44c5ee00000000000000000000000000035f00000001bb000000000000000000000000000000ad00000000002d8002b2dbe492609725880850740b01d1442302c04070140240a,
0x100000000000000000000000ea000000000000000a800000000001610000000000000000000000000000000000000000000000000000000003260000000000000000000000000001180000000000000000029e000000000000000000000000000000000000026e00000000000000000000a700000146000000000000000000000029a000a3695600000000000000000000000279000000018460d8260580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4006d4000030300000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4004b800c1000c9724000005b000dd0000000000000000004c000348000ac35000480004a00209000e000000000c0000570025c00321000000000000000000000000000000000000000000000c4c0000000000000000000000c480000000000000000016c007a0d800000290f80034b0030e00000000000000000194d9964000006d0000000000000002e7000000000000000000ae0030a00000984000000000125001e1000000016e5b4000000000000000000000000000000000035d000000000000000000c5000000000000322000000000000000000000000000000000000000000000000000000000000000000000000000000000027100138000000000000000002cf002ceb36ccb2eca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bc007c4a900000000000000000000000000000000000000000000000000000000000000000000007f80077c0096c0000000000000000000000000004cc00334b00014e001260013400000003560012a78c7d0000000000000000000000000000000000000000000000000000000000000000000000003432f8627d0002c4840035b000000000000000001e9001f77cc00000000000000000000000000000000964009b709000000025fc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001363595d74a4dbe24e002b0abeaeab6ac00000000000000000000000000000000000000000000000000000000000000000003150000000000000000000000000001687e400000000000000000000000000000000000000000000000000005a40000000000000000000000001c19dd910000000090000000000082c218297d5f1bd00000b1ec5b10000000000000000000000000000000000006700000b92e300000c8000000000000033800480000000000000000000014141eeb0000000000001f0c7c00000000000000000000000000000000000000024500000000000000000000000000000000000000000000000000dc17a5d9744e971001140012355653bf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c00234000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6000000e80037000,
0x100000001b20034d002822fcd3bfc0010c0042c000e41a00000a5400190bb1f00000000bc000000820ecf40021f00000000000022a000000000000000c4000afc0000319940000030f002bd00000c6251bf8001b4008ac0011018000000000099400000000000000000000fa9fd50000000000000000ba24c0000000000bc400000c61ba460017800000000002987ed5c0000000000000000000000000000000000000d727a000000000000000000e9221ed0013c00000000000000000000000000000000000594000013b0000000000000d1000005ddd82d400000de7e800ae8652e800000000014cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00000000008500000000000000000000000000000000000000000000000000000000000000000000000000077800000006b0fd80000000000000000000000cc00000228000000032c6800166000002f6089e000d8000000000003d2cc00000000000000000000000000000242000000000000000000000000000000003770000000198000001c345bdc003c06900000000000024ad680000000d5000d95ea4a359000000000000000002840000000000000007766c28400000000000000308c44cfd9c00000000000000000d90000000000000000000027c0000000000b940000000544000000000000000000000000000000000000000000000000000000000000000036c00000000000de963553700000000b8000004540025000514000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5800000000000000000000000000000000000000000037c00000000007b0000000000000000000000000000000000000000000000000000000000000000000372708006bc0000000d108f72f4f0000000000000008111d6180052e2cbab510002e00000dc40029d29c780000225374000006a0000000378002bc00000b0800b0c000024300000000000000000000b84000000000000000000014d0000047c00000003686600000000000019cc7400000007ac00000f23c676000000000000000002ef00000002b6b7c00bbae200000000000000000000000b77bc00000000000000000000000000000000000000036100000002b50000000244a18000000000000000000000000000002b300000000000000000000ac6de000000000000000000000143105c00000001fc4c00329be800d1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000688000000000000000000000000000000000000000000000000000000000294000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490000000000000000000000000000ca00000000000000000000000002320d0006280000000a869f00000001620000000000000000000000000000a00000000000002a700000000000000000000000000000000000000000000097800000000000000000000000000068c0000000000000000000000003010cc0095000002a600000a769b0026400000000000000000000000000014f00000000000000000000000000032700000,
0x1000000033800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c71d8c0000000000000000000000273b700000274002dd0000000000000000000000000000ca6340000000000000000000000c8c00b540000000002d600000002d700000000000000051c00000000000000000000000000000000000000000000000000000000000000000003124061e485ef0500000620000000000000000000000000000000000000000000002700000000000891bc5d504aa1ad1e00000000000000000000000256abaaaa984a118420f0033700000000000000000000000000000000000000000000000000000000000000000000000000000000000006e5708661885e16855a79a2587726799b3695e56cd73400333cc80000331002550000000000000000000000038690d73b8c93ae4b564ed5218b93d905249a2751b31e418d5d10000000000000006fe1e8761c86ac16ea1b5cc9e385723b13945aa2a8ea400ea50a0000020e178f91be8f4000d84c4d06c00002901cc2204c00002910780601c00002920200203135788300040014800000000000000000000000000000000000000000000000000000000000000000000000067c000000000000000000000000000000001b000000000000000000000000000000000000000000000000000000000000000000001d4000000000000000003d4000000000000000120000000000000002aa97000000000009800000000000089c000000000000388000000000000000c300000000000028e0380000000a34000015a0000000000000002c8000000000000cb40000000000000d80000000a3060000000000000000000000000000000cac0000000000001040000000a2c000000000000000ab000000028a1c80000000a241100298a4e99218000000000000002f955800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000000000000000000000000006a000000003ddf800000000000000000000000000000000000000000000000000000000000000000001c4000006a40000000769e07540000330000000032f66910000004ac00000001085f00000a50007da6b79c0000000420000010327121000008a0000000000000000000017e000000000000000976d05fc000000000000001a10004e000003f000000000f89b0000000000001ce98c000000000000002727359500000000000000000000cb8000000043c00001b8469190000000000000007b0af76c000000000000000000000000000000000000000000cb00000000438000010263a3400000000000000000000000000000043400001b700000000000010c0000040400ca800000000c80000083321d900000bec0000000ae185ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d60000000000000000031700000000000000000000000000000069800000005bc590000000000000000000000000000000000000000000000000000000000000000000000000002e400714006a8db,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d080000000000000000000000000000000000000000000000000000000000000000341d033fcf800000000000000000000000000000000000000033d000000000000000000000000000000000000000000000791e6794000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf33b000000000000000000000033ace40000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4294766592 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4294766592

def c_Sw_m5s4_4294766592 : List ℕ := [0x11b322c22c6f91440020090050938a62100090043690070071146bb07f000bc454a50c1b11bb0031b722f1b522e1b322d1b122c6f91440020091b91be00917400522b54b13f5311437a518478b10a0b00130af0647671bb26602226921e41318341118240f18140d18040b17f26122426322525d22225f22326522a95320f5f71135d10e65d31125d81085d51115dd1105c80e55c00e45bc0e35ba0e28a62107fb0857d504d7d717e7dc1077d917d7e110f7cc10e7c410d7c010c7be10b3690071bb00100700b0b50c310a09488c1c046e20e26b0210b3012c710ff64c05163201162f02562a0e16280c262600d61f0356170406130aa611071a26000cc7288000bc45b93672c11740130b110a0af06478a1097671050b3012c710ff0005dc5b92650b422a22a77e2bf0b00130af0647671420b3012c710ff0005d05b92630b42250130b122a0af06477e0987670ac0b3012c710ff0005d05b92610b42242be7822bd0b00130af0647671040b3012c710ff0005d45b925f0b42232bc0b00130af0647801bf7671410b3012c710ff0005d25b925d0b42220734171b841516f419072c710ff00041241040e40c40a2690b421e0031b70971b50961b30951b107f6ba0160040091b91be00917400307e1bb00100700b86917950c0ab000bc47673672c12671bb22278621e52d2240ae0130b122978422852a2bb6da2256d92ba1b80031b51bb1b31741b72235d81085d71bd1b11037dc1077db22736317c36117b35f1bc36510610a0948880208791400b517a46e20e0b3012c710ff62f02562c226a26000cc72880003672c12671ba0091740031b92251b51bb1b11036db2241b31741b722300800900307e86917936601c36528936321336121235f2110050938a62103690071bb00100700b54b13f51c13e51413d50e17851013c50c0ab52c222bc505d26602226920f9142b97a52b826510525f10426322126122025d21f77617776e13b76817676a13a76606478621e0ae0130b12b726b0210b3012c710ff0009535f65d95c95c15bd5bb5b90b420f2b66cb2b51b60031b31741b11031b51bb00800900307e1bb00100700b1b921d869175000bc451d50d36536236035e0042892b46c21ba1b40031b11031b317400800900307e1bb00100700b1b921c1b71b9869173000bc451550d36336035e0042132b36bf2b21b20031b110300800900307e1bb00100700b1b50e01b921b1b721a869139000bc451150d36135e0042122b16bd2b00080091b000300307e1bb00100700b1b92191b71721b51711b3138869170000bc450f50d35f0042112af36601c3652ae3632ad3612ac35f2ab0008a63682100734171b841516f41321841121740f21640d21540b214419072c710ff0009152690b420f21346320f46d2aa46120e46b2a94652104692a84672112c02a7c710ff471212cc728800046e20e0502b903f2b703e2bb04f2b504e2b30447d504d7bc03110a01b10710298a2a610503d9832a546821346b2a446d2a32bd0272bf002bc400cc1a0ff2c12a246f2a146128946328a46528b46728c62f02562600d60f0104712122c304c10901aa26000cc7288000c710ff0502b903f2b703e2bb04f2b504e2b30447d504d7bc03110a01b10504198f2a01071b797a29f2bd0272bf002bc400cc1a0ff2c121163201162600d61f03560f0102c304c10901aa26000cc7288000c7146728c0502b903f2b703e2bb04f2b504e2b30447d504d7bc03110a01b10504198f29e10710197229d2bd0272bf002bc400cc1a0ff2c121063201162600d61704060f0102c304c10901aa26000cc7288000c7146528b0502b903f2b703e2bb04f2b504e2b30447d504d7bc03110a01b10503d98329c1071b696e29b2bd0272bf002bc400cc1a0ff2c120f62600d6130aa60f0102c304c10901aa26000cc7288000c7146328a0502b903f2b703e2bb04f2b504e2b30447d504d7bc03110a01b10503d98329a10710096c2992bd0272bf002bc400cc1a0ff2c120e62600d61107160f0102c304c10901aa26000cc7288000c71461289298a23297a252965622955da294a270a9630293a2129205c2910b229010828f50c03000602fbc400cc1a0ffc7028ea2928da1f28ca1d28ba1b28aa19289a17288000cc7288,
0x100a2090c920718c20d14820b11a20f1472110c8213005c1b00c000bc43be3b71b52340130b11c40af13a78e1c276b13c26602226921e41318341118240f18140d18040b17f26122426322525d22295320f25f22326522a5e11c55f71135d10e65d31125d81085d51115dd1105c80e55c00e45bc0e35ba0e25b80e70b50c37e51c37fb0857d504d7d717e7dc1077d917d7e110f7cc10e7c410d7c010c7be10b7bc03151121210a0940050162c022d5341c150c0045292420080eb86913936001c3632d63652d53672d457f24172c2d36d62d256203605e24071118e20800a20714620d14820b11a20f1472110c8213005c1b00c3690076e30536bb09546e20e26b0210b3012c710ff64c05163607463201162f02562a0e16280c262600d61f0356170406130aa61107160f010a26000cc7288000bc43be3b735e1b322f0502b903f2b703e2bb04f2b504e2b30442bd1862bf23f7d504d7bc03110a01b10522d10722e62600d60f0102c304c10901aa26000cc728800057e56352850d2c005f00922d0502b923e2b523d2b323c2b723b2bb23a2bd0142bf0607cd1197cb0ae7c518d7dd09b7bd0c762f02561f03561d05f61704060f0102c304ca26000cc728800056350d2c010722e2d12be0502bd2d07d82cf2bb2392b52382b32372b92362b72357d409a7e005e63201162a0e162600d2c304ca26000cc728800057e5282c010522d0031b31461b518c20600a2092341b722c2110ea20f18a20d09920b0c6213005c1b00c1bb001000bc43be3b51b81b022c00a20718b2092342110ea20f18a20d09920b0c6213005c1b00c000bc43be3b51b722c2ce3be02b3bd2cd3bb2cc3b92cb3b72ca3b52c90008fc54b3c02292c85730ad9250c55c90e997b11846e20e61f035a26000cc72880007cd4172bf1050b12282c756b0c491d0e85c111797323346e20e617040a26000cc72880007c54172bf1050b121d1446f822f0020090090046bb0971b60031b322c1b522d0050938a62103690071bb001007114000bc454a50c3641b81b01440031b322c1b522d1b721a1b11bb1b92191bb001bc502f00703000054a50c36621c0031b92191b322c1b522d1b721a1b11bb3671741bb00154b13f50d116bc505d26602226921e7a518441318341118240f18140d18040b17f0b001326122426322595320f0af0645f71135d10e65d81085c80e55c00e45bc0e35ba0e25b80e77fb0857d504d7dc1077cc10e7c410d7c010c7be10b7bc0310b50c310a09426501825f02825d04546e20e26b0210b3012c710ff64c05162f02562600d61f0356170406130aa61107160f010a26000cc728800077f7662c121b0031bb0011b71721b51711b3138000bc435f1b81b021328936401c36321335f211369007000bc451d51550f50d36636000421128900501650c0ab51c13e7660647761770ae0130b121b8862c686917536401c36321d36121c35f1150091036d82c536900700700b6d42326bb07f0b3012c710ff000bc45d65d25d05c95c15bd5bb5b93662671b10b410321300501651413d50c0ab76e13b7660640ae0130b121b8862c400700b8691730b3012c710ff000bc46d96d56ba5d65d25c15b936336035e2670b400821d21200501651013c50c0ab76a13a7660640ae0130b121b8862c300700b8691390b3012c710ff000bc46d96d56ba5d65d25bd5b936135e2670b400821c2c20020090052c152b2287852290008876d96d55d65d22670b100800621b18958718846c1872be05098e2312c11c55dc10a5e01c40b00130af17676917850f21100501686917035e1032b903f2b703e2bb04f2b504e2b30442bd1867e51c37d504d7e110f7bc03178e1c278a14310a01b10503d5341c153018550c0041071009830326e32306df0526bb07f96c145bc505d46e20e0b3012c710ff63607463201162600d61107160f0102c304c10901aa26000cc72880005d05bb2671b10b400910321d36401c36321c36121b35f219369007000bc43661b92192c036401c36121a3690070090043631b935f1726bb097000bc450c3661b721a22e6f91440020090050938a62100090043690070071146bb096000bc454a50c1b522d22d6f91440020090050938a62100090043690070071146bb095000bc454a50c,
0x10015240245300261b1216bc50277d409a7e005e63201162600da26000cc72880002bd10500921701b1051991070c77e31987bc0145331ca50c00410b1866e01c96bb07f6340f460f01010901aa26000cc72880002bd1b10092160040082246d31216bb07f000bc452551c51451050e50c1b12150222670ab2651052631422610ac25f10425d1417660b426924726b021c710ff0005b850c0b505f2141b841607341321841121740f21640d21540b21441516f419072c710ff0002690b41b823f10a01b1070c71051557bc0607fb15464c05160f01010901aa26000cc72880005a05632bf05f2351be366219000bc41b90081be09f5d808198b1207dc01593405646e20e62f025a26000cc72880005834172bf1050b12282e57182e420600a20d08020b0cf20f1c82091537291977350cb05e00805b18321300505d00605922d000c1a58758257b57257056a21020f00a20915220719620f0b320b15120d0a171f0ce7310b27191507210a000058257257056a21221005b18322810401b10711961f03510901aa26000cc72880007cd4172bf10a0b11811812b40502b31082bb20f2b903f2b703e2c10947d518246e20e2c304ccc72880002be2bc10a1081832b80502b71822b51812b31082bb20f2c109410b04d46e20e62600d2c304ca26000cc72880007d52be2bc1820031b303b1b502c6d20656de02d00200900523252124651d19552405753006a52d08677b14f77724577e01778a0197870f35d909f0ae0135cd14e5c90e95d00325dc03398b1200b122897f19497b11898203d98e04110401b10b04d1071191bb0017d41c77d009e7dc0157cc01e9240ad934056bc505d92819346e20e0b3012c710ff63201162f02562600d6230b161f03510901aa26000cc728800058357b5775734172bf2671b81b61b00b400800623209d36201c1b40033670203650cd36111f1b30f23690071bb00135f21388906987d0f16cf0f0000bc452c52051c1b81b61b00080052320373be02b21000a3bd0613b70b03bb0cc3b90af3b514d20f07620904605f0cb20d07520b0552070543c101d2130058d60ef8e20ca728068734067000c1a58757b05922d2e336001c35f2e23651068792e136324436706687124388011e00400936900700700b003065000bc46d252551c51451050e0082242326d52e01b00031b90ee1b311d1b71921b51916df11c6d314c0005315295275251ba00921e23a7dd09b10601b10509a7d523962f02562600d10901aa26000cc72880002bb10a20f2367e005e10401b1071197cc23e63201161f03510901aa26000cc72880002b910a1832357e005e10401b10718d7c423b63201161704010901aa26000cc72880002b710a1822387d409a10401b1070ae7ca23d62600d61d05f10901aa26000cc72880002b510a1812377d409a10401b1070ae7ca23c62600d61d05f10901aa26000cc72880002b310a1081085d920f7dc1075f71135c80e55c00e45bc0e35ba0e25b80e77fb0857cc10e7c410d7c010c7be10b7bc0310b50c310a09446e20e64c05162f02561f0356170406130aa61107160f010a26000cc72880009532c11072df05800805b14b0008fd74f5a005e05c1800130b110a0af13b78a14376f13d26602226921e41318341118240f18140d18040b17f26122426322525d22295320f25f22326522a5f71135d10e65d31125d81085d51115dd1105c80e55c00e45bc0e35ba0e25b80e70b50c37fb0857d504d7d717e7dc1077d917d7e110f7cc10e7c410d7c010c7be10b7bc03110a0942c022d52924257f24151521151c2de50e2dd00514a50c00453018500809d88d19036201c3652dc3672db72c2da6d62d96cb2d86bd2d756203605e09c71114920a00a20718c3610e06df02c6bb0961b40031b72892110ed20f0ec20d18f213005c1b00c3690071bb00135f21346e20e26b0210b3012c710ff64c05163201162f02562a0e16280c262600d61f0356170406130aa61107160f010a26000cc7288000bc43be3b92081b81b21b017f00a20b11b20718b2110ed20f0ec20d18f213005c1b00c000bc43be3b92081b728900a20718b2091c61b60031b523420d14820b11a20f1472110c82130051b322fc1b00c1bb00135f213000bc43be3b71b81b0234,
0x10c33005d023198325357b1c796a15f56205946c1872be0502bd2362c10c32b903f2b703e7d504d2bb04f2b504e2b304450c2147bc03146e20e62600d60f0102c304ca26000cc728800010b0b504d2312692ff5620592be0502b903f2b703e2bb04f2b504e2b30442bd2367671d72c10c37d504d7bc03150c2145b81a446e20e62600d60f0102c304ca26000cc728800096b5d010b0b523101c36717936517536317336113935f17086807e0020090050938a621054b25236900700700b7fb085009186bc502764c051a26000cc728800050d2bd10b23602226301f26107878a2fe5dd23126501825f02825d04577e2fd26711698f1897671d75871885b81a450c2147e110f46c18746e20e26b021c710ff632011a26000cc728800096b5d02bf26810b0b523102b3bf0373b90ed3bd1a33bb0d63b70c83b50ea21000a20d23620f23920923820723720b1d105f2355a112257b1c75620592be0502b903f2b703e2bd2512bb04f2b504e2b30442c10c37fb0857d504d7bc03110a01b10708296a0a25b821410523a3c101d21300505d006c1b00cbc502f00703046e20e64c05162600d60f0102c304c10901aa26000cc728800050c0b521423b77f2505d003298203d46e20e62600da26000cc728800050c1050b523a02b3bf0373b90ed3bd1a33bb0d63b70c83b50ea21023a05f2143c101dc1b00cbc502f0070300005b850c0b521415e2101b974f1808fc22954a2fc5a12fb05f2472bc1082bf00e58715d26802226723b7a52fa5f62f99a82f83c101d21300505d00625d1bf2631d626510925f19ac1b00c78124f79b1d578b0d2bc502f5d21a25ec1a110b1d45dc0330070302610989841a099e19f7fa1557e005e7e219998e04146e20e26b021c710ff64c05164219e6340f46320116280c2a26000cc728800077e50c1050b523b10687914036414436621c1b11bb1b91be54b13f00917abc505d0007a450c2670b523b02b3bf0d53bd15c8be0d405a0080590b73bb24e3b50993b918f3b71487110f520c00a20923820f23920b1d12072375621d32680222670ab2651052631422610ac25f10425d1413c101d21300505d00605f2147660b426b021c710ff000c1a5b850c2100b523a0d48bf0d505a0083be2210590b705d0063b90ec3b71473b518a7111d2000c1a56350c20f05e2391d13ba02b3bf0d53bd15c8be0d405a0080590b73c101d05d0063b50c63b909c3b711a711149000c1a56350c20b05e1d124c3b802b3b72403bf0d53bd15c3bb1d13b524d8be0d405a0080590b73c101d05d00671118e000c1a56350c20905e2382f73b602b3bf0d53bd15c3bb1d13b924c8be0d405a0080590b73c101d05d0063b51d071119d000c1a56350c20705e2372f605a0080590b77280807110f500057a56320d05e05c23624a3bc02b3c101d3bb158000c1a3be3b83b63b420f05e22118005f2355a11225620597fb0857bc03164c05160f010a26000cc72880008fd74f2bf10b05c2200031b50d31b11cf1b719c1b30f26c90b66d119b6cf0f01b91be1bb00151b15b5231ce52115a009186bc50277cb0ae7d31cd7d11cc6251596230b161d05fa26000cc72880003682bd10700521f2f520e00a20d2f420b2f32092f22072f100074e2122101b916f26802226322126122025d21f41407726713e7762f07862ef26510925f19a78b0d20b423651e2ee51d2ed6cc2ec6cb2eb1b00031b71b98792ea1b509d0091851b311d6df2e91bb00126b021c710ff000bc45e15dd5d85ca5c858b53046a3be3632bc2101b800516f2e877924b0b00130af01978b06a2660774152360b3012c710ff000bc45dd5ca53051f46a3be2bc2100b42362e79262e60b00130af0389390d10b3012c710ff0005dd5ca53051f4150b423602b3bd24a3bb15820e00a20d1cb3c101d213005727249000c1a5783be3b83b63b421020a20820605e05b2180130b10870af05879715776e0b50b3012c710ff0005e95c02610b42170130b10d00af01777f0457681560b3012c710ff0005d15ba25d0b42160031b92481b70971b50961b30956ba00450d0147bd0c710601b10b1861052171b12161bb001bc502760f01010901aa26000cc72880002bd0091860031b71921b51911b90ee1b311d6d314c6df11c1bb,
0x120d097000c1a58b5875733be3bc3b421020e20605e05b1042597201dc8cf30820800a21300520b09c000c1a5733b921020e20c20605e05b10424e3ba02b3b918f3b71483c101d000c1a3be3bc3b420d05e09702b3bb1de3b725a3c101d8e61dd7390d8000c1a58b3be3bc3b83b420905e05b09630771f3068cd30520c00a2092597201dc8cf25800057357151c51a3bf21221020e20a20605b0952481b80031b70971b50961b30951b107f0006bb1ba07f07341125740f1db2660b44130d740d0a340b0f792c06c0b00130af0175d003298203d0b504d46e20e4190720b3012c710ff62600da26000cc728800077e4164141050b41609791da5c60a57ca02392212457018356b0297c521d57301e7cd18158322805a00805f0b905922d74e1b957a00f5a015458600e10b1d421300505d0067d409a7fa1557e005e7e219946e20e64c0516340f463201162600d61d05fa26000cc7288000c1a4172bf2101050b10d230405e0373be02b3c101d3b50ea3b70c83b90ed3bd1a33bb0d6000c1a2110090c307341125640f25526402225f0c326301f25d06278a0429390b44130d740d0a340b0f792c06c0b00130af0175d00325dc03326109898203d98e0412691b80b504d46e20e41907226b0210b3012c710ff63201162600da26000cc728800077e4164142661050b430341007340f30293c0b878f3014130d740b0f79441a592c06c0b00130af0585e01235d00325e80a49921d998203d99a0f640d2547970880b504d46e20e4190720b3012c710ff63e06b63607462600da26000cc728800077e41641425f1050c30734130d740d0a341102a40f03440b047419072c710ff00093992d4164140b40031b70971b50961b30951b107f6ba01600400900307e8691393690071bb00100700b1b91be000bc450d00807e0031b70971b50961b30951b107f6ba0160040091b91be00918600307e8691393690071bb00100700bbc502700050d2bd0940031b70971b50961b30951b107f6ba01600400900307e8691391b91be3690071bb00100700b009186bc50272bc1082bf00e58715d78b0d25dc0337e005e98e04110401b10722e5621d32c10947660b450c21410b04d26802226717025d0c325f1042611412651052631425b90a296b17346e20e26b021c710ff63201110901aa26000cc72880000b504d00e58715d2be10878b0d22bd0145dc0337bd1d87e005e98e04126802210401b50c21410b04d26717025d0c325f10426114126510526314210708246e20e26b021c710ff63201160f01010901aa26000cc728800096b0b51731d579a1d65ec1a199e19f10401b10708296a0a25b80b476714210b04d46e20e64219e60f01010901aa26000cc72880002630b51421057660b45b90a296b08210601b10504198f0335dd0d210b04d78a10946e20e63201160f01010901aa26000cc72880002650b51052505d003298203d10401b10708296a0a25b80b410b04d77e0987670ac46e20e62600d60f01010901aa26000cc72880002610b514119a78b0d25dc03398e04110401b10708296a0a25b80b476710410b04d46e20e63201160f01010901aa26000cc728800025f0b51040c32be1082bd0147bd1d810401b10708296a0a25b80b476714150c21410b04d77f04546e20e60f01010901aa26000cc728800025d0b50c30031b70971b50961b30951b107f6ba0160040091b91be00917a00307e8691393690071bb00100700b50c214bc505d0002670b517015d78b0d258600e5dc0337e005e98e04110401b10722e5621d326802226717026510526314225f10425d1417660b45b90a296b0c32c109410b04d50c21426109846e20e26b021c710ff63201110901aa26000cc728800077e2bf0b50c30031b70971b50961b30951b107f6ba01600400900307e8691391b91be3690071bb00100700b50c21400917abc505d00077e2670b517017936601c36517536317336113935f1700008693681391bf78124f25c0222671167671d72631d626915d26510925f19a79b1d578b0d25d21a25ec1a158600e5dc0339841a099e19f7e005e98e04110401b26109850c21410b04d5b81a410708246e20e26b021c710ff64219e6320116280c260f01010901aa26000cc728800096b77e2bf0b5,
0x107e05e0370090c3c1b00cbc506e0003bf21105b14825150d0940007bd2bd09409d36201c1b40033650cd36111f0091ea1b30f23690071bb00135f21387d0f16cf0f01b9219000bc45203661b61b000514209d36201c1b400335f2131b11483670203650cd36111f1b719c1b30f288906987d0f16cf0f00040091b91be00921e52831b52631a54031978231878031779a3165d425d5d21a25ec1a152114152d14298625c9841a099e19f00310452405753006a26602226501825f08826301f26107825d06277e01779605878a0193690071bb00100700b5d00325e80a45dc033bc50f898203d99a0f698e0412691b80b504d46e20e26b021c710ff64219e63e06b63201162a0e16280c262600da26000cc72880003bf2bf1050af05b14131589d3146ef31336201c36900735f115000bc45413663643601b10080051480569350f34160737860864151052660225d909f4130d740d0a326501825f08841102a40f03440b04726301f26107825d06298b12092c04377e01779605893803878a0197dc0155d00325e80a45dc03358203c98203d99a0f698e0418de1292691b80b504d46e20e41907226b021c710ff63e06b63201162f02562600da26000cc728800052d3bf2bf1050af05b14224677b14f9281934160734151a62660225cd14e4130d740d0a326501825f08841102a40f03440b04726301f26107825d06297f19492c04377e01779605893803878a0197d009e5d00325e80a45dc0335761e998203d99a0f698e0418d21e82691b80b504d46e20e41907226b021c710ff63e06b63201162600d6230b1a26000cc72880005213bf2bf1050af05b1410734151a641326740f1db40d26640b26526602226509592b2645cf2639812627d226157824926307941126077706d9250c55c90e997b1187cc01e25d1e42611e325f1e53b50995720a04170d2c1b0027261cb7200a12691b80b504d46e20e41907226b021c710ff62515961f035a26000cc72880005313bf3bc2bf21020e20d2061050b105b0950031b50d31b30f21b725f1b10fa6c90b66cf0f06d119b6dd1280040091b91be00921e52831252631151b25e8cd31093030f92e30e5211639290f95cd14e97f1947d009e57612772412620c00a20b16220915271f0ce57109552330d78330c78130b52f1258e10bc0031045850bb5241e77df1e692c06c98c1615d425d5d21a25d00321bb00100700b2130055da0ba4140b44170d298625c9841a098203dbc50f8c1b00278808a77f01846e20e6310a962a0e16280c262600d6230b1a26000cc728800092a5735313bf3bc3b42bf26521020e2061050b105b09502226307926708626502e25f1e525d1e42611e377706d78703a4170d20b00130af11a5c90e997b1185d909f7cc01e98b1205720a07dc015c1b0027200a158203c52c1e22691b80b504d46e20e26b0210b3012c710ff62f02561f035a26000cc72880008df3bf2bf21020d10505b11a0f39340567860864160732660224130d740d0a326501825f08841102a40f03440b04726301f26107825d06292c04377e01779605893803878a0195d00325e80a45dc03341510598203d99a0f698e0412691b80b504d46e20e41907226b021c710ff63e06b63201162600da26000cc72880005d858352d1050af11a02226501825f08826301f26107825d06277e01779605878a0190ae0135d00325e80a45dc0330b108198203d99a0f698e04193425b2671a62691b80b504d46e20e26b0210b3012c710ff63e06b63201162600da26000cc72880005d852d41510510511a3b602b3bb0cc8e208973505520a00a2090963c101d213005000c1a58b5873be3bc3b83b421020e20c20605e05b0960031b92191b303b1b70481b502c1b1052367066bc51e16d20656de02d8800d90005315251ba00310430a7201dc20a0958cf2583be10451d30951b1e09250c505a0089230a505f0b95c90e905922d5c716074e1b997b11858a03957a00f5a015458600e9791da21300505d0067cc01e7e41df7d409a7fa1557e005e7ca02346e20e64c05163607463201162600d61f03561d05fa26000cc7288000c1a5735714153bc3b42bf21020e2061050b10950cc3ba02b8e20893b711a73505520a00a2090963b91043c101d213005,
0x116425d21678703a78e0b85d909f5bd26d5bb1450b001398b10296f1b696d1000af1a92691b80b504d46e20e26b0210b3012c710ff62f0256130aa611071a26000cc728800093c5e15d15342601070ea1a33bc02b3b90ed3b70c83b50ea3bb0d63c101d000c1a3be2110c80365630d48bf0d505e03771108b3be02b50d07e3b90ed3b70c83b50ea0090c3bc506e21000a3bd07c20f0b33bb26c20d0a120b1622091522071963c101d2130058df03c7310b28cf26b7210a071f0ce000c1a58257257056a05b1751758df1e22111485730ad8d70bd9251735252681b921900200900900436717921300500521f6bb07f56b0c45c71605d909f10b031c1b00c3690071bb00100700b5d003252d05c50d0141b118191d17a9791eb98b1027dd09b7bd0c7bc50f82bf1709820fb46e20e62f02562600d61d05f60f010a26000cc72880007d44173bf2bd25c10705b14831f36401c36131e36708f88b31d87f31c3631ef8771ee35f1150020090090dc00521f52f0a751b15b5231ce52d05c36900700700b7df26a7cb0ae7d31cd7dd09bbc50276dc0fa6db2696d01cf6c81ed6310a962f02562515961d05fa26000cc72880002bd1b11071810031b30531b70481b502c1b10526e208e6de02d5340db5300267e41a87e012a99312398f0335e10da5dd01978f07078b01f2620222610b526705726501825f02876f1ec77e0171b91be0ae0130020090090040b10e800521f6bb07f5c11175d00323690071bb0010070309731015252689820fbbc502750d0147bd0942691b80b504d46e20e26b0210b3012c710ff63607463201162600d617040a26000cc728800091d7d42bd25c10717a02226107826307026709026501825f02825d04578a01978e0da78907b77e0170ae0130b10819360495db1619340565d909f5840bc98d1e658203c98b1208e01257de0a78de1297dc05c52e0a652c0690040090031045e01235d00325240245300265dc0339921d998203d7d409a7e005e98e04110401b1071790090046bb07f1bb00100700b50d0147bd094bc50f888a08f8880208810662691b80b504d46e20e26b0210b3012c710ff6360746320116310a962f02562600d10901aa26000cc72880004173bf3672be2bd1b010a05b1790031b30531b70481b502c6e208e6de02d5340db5300267e41a87e012a99312398f0335e10da5dd01978f07078b01f2620222610b526705726501825f02876f1ec77e0170ae0130b10e891c0c456a1755730ad92517325d2165d00329820fb8d70bd7d50245250d91b91be00200900900421300500521f6bb07f8df1e2c1b00c3690071bb00100700b5c71605d909f5c111752d05c5bb14550d014211148bc50f89791eb98b1029731017dd09b96d1007bd0c72691b80b504d46e20e26b0210b3012c710ff63607463201162f02562600d61d05f61704061107160f010a26000cc72880008804173bf2be2bd1b010705b17900a20f07620904620705b72806f57a05a92c0430ae0130b108193405658217520d0a120b1517210a07191500b504d0b3012c710ff0008de8d65d85d15c657256a41721221005b17500a20904620705b72806f57a05a92c0430ae0130b10a592212457018320b15120d0a120f0b37191507210a07310b20b504d0b3012c710ff0008d65d15c658257256a41721221005b1750031b70481b512b1b308d6de02d6ea07a53002653c08c7e012a7ec1a798f03399b0a45dd0195e921778b07826002226307977724526705726501825f02877e0170ae0130b10c55d00325c90e95c11179820fb97b1b79731017d50242691b80b504d46e20e26b0210b3012c710ff63e06b63201162600d61f035617040a26000cc72880009255242bd25c1ba1b81b010700317318357301e57102356b0295830157cd1197cb0ae7c518d7dd09b10601b10517010b0857fa1225a014b74e1b9213005211148c1b00264c05162f02561f03561d05f61704010901aa26000cc72880004173bf2bf05b1700d20b0013211148c1b0020af1410b504d0b3012c710ff0004173bf2bf10505b1700502b903f2b703e7d51822bf1222bd0942bb04f2b504e2b30447fb0857bc03164c05160f0102c304ca26000cc72880005a12c010b15d0365630d471108b8bf0d550d,
0x15b8022073419072c710ff00041641441241040e40c40a0210502c304ccc72880002c02be2bc2ba2b82b62b42b201b0222691b80b504d26b021c710ff00026626426226025e25c01a01b10901acc728800010a1061040130130b504d0b3012c710ff0000b00ae01227688c14a6df02c1b40031b30536e21ae89116836401c36117a3631735340db5300267e41df7e005e10401b35f21310721f1b721a1b92193690071bb00110b03150d014bc50277bd09463607463201160f01010901aa26000cc72880003662bd1b00051730eb0090041b20036bb07f1b50e01b92191bb00136702050d014bc50277bd09488917b0003612bd1b61b017a0de6eb08d53c08c1b20037ec1f71b509d10401b00900410721f6bb07f1b92193690071bb00110b03136702050d014bc50277bd09489916788917c63e06b60f01010901aa26000cc72880003632bd1b61b000517301c3670663611f836527636319088011e8980de88c14a00400900302d52402453c08c5300267d409a7ec1f77e005e10401b10718135f1150090046bb07f3690071bb00100700b10b0316eb1666df0526d312150d014bc50277bd09463e06b63201162600d60f01010901aa26000cc72880002be2bd1b115827236601c3652732110c8c1b00c36900736309d3610e0000bc43be3bb35e20b1b50590080ea0130b10630af04393604992d05a4161ac46d15f2bf06058416557b19756203605e0977331ad7280807110f520c00a5d00322091c620b11b2070ed9820fb3bf0bd7d50245250d988106636621a1b60031b51732110d620f1581b30ea3b50838d61f33bd1f68d21f21b91be00200900900421300500521f6bb07fc1b00c3690071bb00100700b5db16150d014bc50271b118198d1f596b0827bd0c72691b80b504d46e20e0b3012c710ff6310a962600d60f010a26000cc72880003bb2bd1070d602225f08826706a26301f26107826508a25d13179605878a01978907b0ae0130b10639360494161ac46d15f2bf06058416556203605e0977331ad7110f520c00a20b1832090c92070ed3bf12e8ee1f05e80a45dc03399a1a798e12a7ed08c7e102653d07a53102d0020090090dc2110d620f15821300500521f5db16152d05cc1b00c36900700700b3b50833bd1f61b90ee98d1f57dd09b96b082bc50271b11817bd0948d61f38d21f26eb12b6df02c6db1f12691b80b504d46e20e26b0210b3012c710ff63e06b6320116310a962f02560f010a26000cc72880003bb2bd1b51071730ea91d17a92517325d2165d003236601c9820fb3650cd3bf0bd7d50243631ef87d2755250658771ee3610eb0020090090dc00521f51b15b52d05c52115a5bb14535f1383690071bb00100700b1b91f47cb0ae7dd09b7d11cc96d100bc50271b11818d61f36db2746d303b6ce0f26c81300b504d46e20e62f02562600d6230b161d05f611071a26000cc72880003bb2bd1b31070ea0130b10f90af03892819393912f4161ac46d1892bf0235870895761e95700ce05a00805f26f0592735dc03336401c98e12a3672727e10263bf12e53102d53d07a36309d0020090090dc2110d605d00600521f5cd14e52d05c35f1713610e0c1b00c36900700700b3b90a897f2717cb0ae7dd09bbc50278ee1f08e30cc8d21f26eb12b6df02c6db1f173505571e1622691b80b504d46e20e0b3012c710ff63201162f0256230b161d05fa26000cc72880003bb2bd20b1b510718318b1b60031b518c1bb0011b3146000bc43be2102071b81b00ed0130af0430b10dd92d05a91427057b1975620367280807110f520c00a20b26f05e0ed41607340d32440b32341512d93c0ea26121741126020932240f3215e01235e80a49921a820714699a1a74130d77e50db2110d620f15821300505d0063b90a87ed08c5d909f5c11175b90a253508ec1b00c8ee1f053d07a98b10297310196b0826eb08d6e30530b504d46e20e4190720b3012c710ff63e06b63607462f02561704060f010a26000cc7288000bc492491c5d13be3bb3672bd1b31070030ea3209350810b00130af04392d0d70b504d0b3012c710ff0005d85d14130d726b8ce26c05a0080591ab8e71de5730ad58a12c00093d9244173bb05e05c0ed02225f26e26502e2671aa26307076b,
0x1c1a41625f20f1df33d2691b80b504d000c1a41625d20f1dc33c2691b80b504d000c1a4164133bd26320d05b1db1a1000c1a41640d3bd26320d1da1e32691b80b504d000c1a41626120d1d91e52691b80b504d000c1a41625f20d1d81e42691b80b504d000c1a41625d20d1d733b2691b80b504d000c1a41625f20b1d633a2691b80b504d000c1a41625d20b1d53392691b80b504d000c1a4164153bf25f20905b1d43382691b80b504d000c1a4164133bf25f2091d33372691b80b504d000c1a41625d2091cd1ac2691b80b504d000c1a46c4162be1ac336cc728800046b2bf1a61a60b504dc710ff0004152670ff267c710ff0004132671cc257c710ff0004112671c71dbc710ff00040f2671c3266c710ff00040d2671bf265c710ff00040b2671b73350b504dc710ff0004132651b6256c710ff0004112651a8255c710ff00040f2651a7334c710ff00040d2651a4333c710ff00040b2651a3332c710ff00040f2631a2331c710ff00040d2631a1330c710ff00040d2610852540b504dc710ff00040d25f05108564c051a26000cc72880007fb10b00015564c051a26000cc72880007fa1051551a763e06ba26000cc728800099a7ec10706b0f663e06ba26000cc728800099a1050f61f763e06ba26000cc72880007ec1051a01c3636074a26000cc72880007e510b0741a8636074a26000cc72880009927e410719f1d9636074a26000cc728800099210519e1df636074a26000cc72880007e410519a1d46340f4a26000cc72880007e310b0f432f6340f4a26000cc72880009907e210719932e6340f4a26000cc728800099010517e1996340f4a26000cc72880007e210510f10f632011a26000cc72880007e110b01112a632011a26000cc728800098e7e010712a041632011a26000cc728800098e10504105e632011a26000cc72880007e010505e1f56310a9a26000cc728800098d1070a926a6310a9a26000cc72880007df10717d1e66310a9a26000cc728800098d7df10510210262f025a26000cc728800098b10702509b62f025a26000cc72880007dd10709b12062f025a26000cc728800098b7dd10512022762c226a26000cc72880007db10b0fb17d62a0e1a26000cc72880007d910b0e117e6280c2a26000cc72880007d710b0c20fb62600da26000cc72880009827d410700d03d62600da26000cc728800098210503d09a62600da26000cc72880007d410509a1cd625159a26000cc72880007d3107159262625159a26000cc72880009817d31051942716230b1a26000cc728800097f1070b11cc6230b1a26000cc72880007d110718f1946230b1a26000cc728800097f7d110518d32d62132ca26000cc728800097d7cf10510e10e61f035a26000cc72880007cc10b0351b761f035a26000cc728800097b10718c11961f035a26000cc72880007cd10711911861f035a26000cc728800097b7cd1051181eb61d05fa26000cc728800097910705f0ae61d05fa26000cc72880007cb1070ae1da61d05fa26000cc72880009797cb10518b32b61932aa26000cc72880009757c710510d10d617040a26000cc72880007c410b040101617040a26000cc728800097310710118d617040a26000cc72880007c5107186233617040a26000cc72880009737c510510c10c6130aaa26000cc72880007c010b0aa1b66130aaa26000cc728800096f10710b10b611071a26000cc72880007be10b071100611071a26000cc728800096d107100329611071a26000cc728800096d7bf10503103160f010a26000cc72880007bc10b01008260f010a26000cc728800096b1070820c760f010a26000cc72880007bd1070c71d860f010a26000cc728800096b7bd10518332846e20e0009a85f71810a446e20e00099b5e80a412346e20e0009935e012332746e20e0009915de17a03346e20e00098f5dc03316146e20e00098c5db16109f46e20e00098a5d909f03246e20e0009835d003226346e20e0009805cf16014e46e20e00097e5cd14e32646e20e00097c5cb1450e946e20e00097a5c90e916046e20e0009785c711732546e20e0009745c30a211746e20e0009725c107326d46e20e00096e5bd07214546e20e00096c5bb0500a246e20e00096a5b904c1a446e20e00096b,
0x101f25f08826709026508a25d13178a01979605878907b0ae0120b10819360499340565840bc58203c05a0080591f75db1615d909f98d10298b1208e01257de0a78de1297dc05c52e0a652c06988a08f88802036617300400900900400310450d0145300261b11587bd0945e01235240242bc1825e80a45dc03399219e98203d7d409a99a0f67e005e98e0411041072bf20e05d0066bb07fc1b00c1bb00100700b000bc45874173bf26005e10721136121250c0ab50e17851013c51413d51c13e76606476817676a13a76e13b7761770ae0120b110a35f21378a1431b110326601a1b92192651eb25f1e525d1e42631e63671745dd1105d71bd5d51115d31125d10e65c80e55c00e45bc0e35ba0e25b80e72c001b2b903f2b703e7d51822bd0942bb04f2b504e2b30447d70c27d90e17db0fb7e10117cc0357c40407c00aa7be0717bc01010a21453010700518074e1b9211037213005c1b00c2bf20e000bc45874173bf26010405e1070b25830567300b39350f320e00a78602e2090d826401a7381dd25f0882671aa26307058a12c79605878e0da93c1a90ae0120b121657a3445e012399219f7e50db8e71fd5353438d63425e80a499a06b8911687ed08c36401c53d07a3610e036309d6eb12b1b40031b303b6d20655240247d41481b721a36717935f2130020091b91be5c90e95c71175d909f5c107300900425d1f097b18c97905f98b02597310150d0141b11587bd0941060132bc10810b15d2c110795227820d07520b0552070540051807340895a014b74e1b905a00821103721300505d0066bb07f0590cac1b00c3690071bb00100700b2bf20e8e3132000bc45875304173bf26010405e10720f56b0c45711245730ad58305691d0e89230a59250c5935081000c1a5d85c85c65c058757b4172100b121601a26705726307926502e77e06c77706d78703a0b00120af04392d05a57b0ef25f1f30580085d003205b14898200d8d70bd7d50245251040020095c90e95d909f5bd07200900405d0066bb07f97b18c98b02500521f96f10b25d1f050d0147bd094c1b00c3690071bb00100700b1060132bc108000bc45314173bf2be26010a10405e2140031b721a1b50d33670206c90b68890691b303b0040091b91be6d22240031041b121500900451b1fc51d19552d08651516952405750f1fb5111fa50d11626601a26307926502e77e06c76b1647690d07671f976f08777507d77706d78703a0b001225d1f20af04325f1f35c90e95c71175d909f5c10735bd0725bb0505d00325b904c97b18c97905f98b02597310196f10b96d10098200d96b08210601310509a92d05a7d500f53013257b22d8e20ca6bb07f10b01105800805d0061bb00100700b7e018805b170c1b002000bc45874173bf2bf26005e20e21f1060132bc10810b15d2c11079522785a01808fc22954a0933c101d05d0068a6210c1b00c369007000bc474f4172be10405e0051801af73327720e00a8e01252110373be1f53b725a2090d88e61ab7380fc58a12c93c0b878f07026201a58504925f02825d04526708626502e93706377e06c78703a0b00120af04392d05a4161ac46d25305f0cb20d07520b0552070543b90af3b514d21300573406757b22d8e20ca5d0032000c1a9835e15da5d858752f52d2be2600591f722120e00a2130052110c8000c1a3be3b83b63b420c20a20820605e1f518946c1ac41712f000c1a98f9395862be18926e76b1640b00120af01777f0280005d15bc25f1f30120af0170b10d077f0457681560005d15ba25d1f21045240245300260020090090047d400d7e012a00521f6bb07f98303298f0333690071bb00100700b5d10175dd01950d014bc50270ae0122bc1080b10d05bb05010b01078b06277f04576815696d1007bd0c70002be25d1071f02320b504d00058357b5775734172bf2671b81b61b000800604d1030b504d000bc45d65d25d05c95c15bd5bb5b93662671b110322a0b504d0005dc5b92651eb2250b504d0005d05b92631e62230b504d0005d45b925f1e52220b504d0005d25b925d1e43412691b80b504d000c1a4164153bf26520f0af1b83402691b80b504d000c1a41626320f1e333f2691b80b504d000c1a41626120f1e233e2691b80b504d000,
0x18810663661730040091b91be0090042130050031046bb07fc1b00c1bb00100700b50d014bc50271b11587bd0945dc0335300265d00325240242bc1825de17a2bf02298e0417e005e98203d7d409a99017e00026110507821805a0083b917f05d00605906720915320b11b2070ed3b522c3b7234c1b00c7351553bf107000bc45875784172101b81b71b21b005e1571f53b917f2091c63b522c3b72343bf107c1b00c05f0cb20d07520b055207054000bc47355874172101b81b71b21b01551899380425870cb0b001273427d0af0be05e0375dc0335300262bc1825de17a3be0c898e0417e005e7d409a99017ec1b00c1040b52bf02278d16a78b078bc506e00026121114801b2b903f2b703e7d51822bd0942b30447bc01010a01310715d2bb3492b53487e10b52c121b2bf02277e0987670ac000bc42611040b51577960585e80a499a06b7ed08c53d07a6eb08d1b20031b70481b502c6de02d0ae0120020091b91be0b107d0090045c711750d01400521f97905f1b11585300267bd0946bb07f1060132bc1083690071bb00100700b2bf02277420110b011000bc47e12611040b510687914036414436621c1b11bb54b15e74f0b95a023556203671108b1b91be50d07e05e0370090c33be0c8bc506e210022c1b0020002bf2610221e220e00a20d1d920915220719620b27c71f0ce71b27b05a00805f0b95a01547fa15556d27a5710237c710d7cb18b9740a29781175c22794170d25c607d0b001205922d0af0be58600e57a00f5de17a7e005e7d409a99017e10402277034774e1b921300505d006c1b00278d16a7742010002bf26121002200a20b1492091532072007100367350cb7371ff05e14820f1e220d1d941705a57b20f21117992c0435d00329821705881fe7e219999117a5df0be0ae0120b108757301e5710235c107356b02958301558600e5630607cd1197cb0ae9731017c51867dd09b7e015d7bd0c710601310b02276e0b5213005c1b00278d16a0002bf26110402208b71003650d07e05e0370090c33be0c8bc506e000c1a58756226121117908b71003650d07e05e0080090c3bc506e05b17505922d21020f05d00657301e57102356b02958301558600e56306057a00fc1b0027cd1197cb0ae7c51867dd09b7e015d7bd0c77d400d0009822bf2611071701815f61840b00120af0645b80229a93467a434596a15f46c1875a11225620597670ac7fb0007bc0100002bf26110b0220120af0190b10875dc0335c107378b07876e0b598e12a9731010007e026110715d08474109159204a20800a7ec06b20b05520705499b0a47340675e90580580080ae01205b1750b108757301e5710235c107356b0295830157cd1197cb0ae9731017c51867dd09b10601321300505d00679715776e0b558600e10b011000c1a7e12bf26121020e20c10405e1480120af0430b10875d00325c107398200d97310110601310509a92d05a7d500f57b22d05800805b17076e0b526010710b0117e01882be14805d006c1b00c000bc45874173bf05e1070120af0190b10875dc0335c107398e12a9731017e10261060132bc10810b15d5a014b05a0080590ca8e313253117900518010514874e1b92c121b21103721300505d00679715778d16a78b07877e09876e0b57670acc1b00c260107000bc45874173bf2be05e14801b2b903f2b703e7d51822bd0942bb04f2b504e2b30447bc01010a1792c121b77e0987670ac000bc45875312be26110400417908c53d07a7ec06b6eb08d99b0a41b20035e90581b70481b502c0ae0126de02d0b10870020091b91be5c10730090046bb07f97310150d0141b11587bd0941bb00100700b79715776e0b51060132bc108000bc45312be26110a1040041792777321af20e00a20909120d07520b05520705474008473406705800805b03c5850495830569370639350815db1615d909f98d10298b1208e01257de0a78de1297dc05c52e0a652c06988a08f88802036617358612f5921b00040099380429441a50090040b001200310453002650d0141b11587bd0940af01921103721300505d0066bb07f5240242bc1825e80a45dc033c1b00c1bb00100700b7d409a99a0f67e005e98e041000bc479678c78a4173bf2be10505e14801a263,
0x127f7e319878b06a7e102653320353102d6e11b26df02c1b40031b703e05b1755850495730ad57112458305656b0c44160214150ff26601a1b91be4111b34130df40b0bf26307940f16d40d16c25f0c026502e0020090090049290f993706377706d9250c59230a577507d93508178703a91d0e821300505d00600521f6bb07f5cd14e5db1615c90e95c71175d909f5c1073c1b00c3690071bb00197f0b198d0a997b18c97905f98b025973101bc502f10601300703010b0101b115850d0147bd0942bc01125d0271050352610220002be2101b20b103e20f58618957a05a9380425730ad57112458305656b0c492c06c5dc0334160215d003298e12a77f0574150ff98200d78b06a7e102626601a7d502453102d4111b34130df40b0bf26307940f16d40d16c25f0c026502e5250d90020099290f993706377706d9250c59230a577507d93508178703a91d0e80090dc88106600521f5cd14e5db1615c90e95c71175d909f5c107352d05c36621ac1b00c36900797f0b198d0a997b18c97905f98b0259731017dd09bbc502f10601300703010b01050d0147bd0942bc01125d0271050356df0486db2062610220002be2101b71b20b103e01a26320525f20477b27e5cd14e97f18d7d015a5200f06ce19c1b60031b503526708626502e78703a5d909f98b1207dc05c1b303b52c0696d211e8880208810663661731b91be0040090090040031046bb07f1bb001bc502f0070301b115850d0147bd0945300265240242bc01125d0277e005e7d409a2610220002be2101050b103509620d09720f0b33bd07c7310b28df03c05a0080591f73b917f2090c92070ed3b522c3bf10705f01b58816b58504958a12c58305641602158618941102a93c0b893a1b193804278f07078d0fd78b01f26201a40f16d40d16c25f0c09230a577507d5c711797918b7ca15b40b0bf26708626502e9370634151054130d793508178703a5db1615d909f98d10298b1207de0a77dc05c52e0a652c06921300505d00688a08f888020c1b00c51a0b6366173bc502f00400900703000914c00320350d0147bd0945dc0335e01235d00325240245de17a5321981b90ee1b303b1b11212bc01125d02798e04199219e98203d7d409a99017e7e210f6e11b26df02c6d21916c80d32610220002be2101b51050b10350a752e0a67df10288a08f98c1613661735da0ba0040090b00120031040af0585300265240245e80a47e005e7d409a99a0f61040131071f079734f0090046bb07f1bb001bc502f00703010b0101b115850d0147bd0942bc0117881310002be25d02720020600a20d1ad20f1c82091537371ff20b2027321657350cb00058958758421221005f01b1856df0481b60031b30536e21c11b51b26e034e00807e50c21c54b13f53114353334d5351c27a518478b10a78d34c78f1c40b00120af06435f2131b11031b921926601a2651eb25f1e525d1e42631e63671745e11c55df34b5dd1105d71bd5d51115d31125d10e65f71135c80e55c00e45bc0e35ba0e25b80e72c001b2bb04f2b504e2b30447e50747e30f47d90e17db0fb7e10117cc0357c40407c00aa7be0712b903f2b703e1bb001bc50277fb0007d70c27bc01010a1087d51822610220002be2bc01121136121200501650c0ab50e17851013c51413d51c13e76606476817676a13a76e13b7761778691396bb07f3690071bb001000bc45c95c15bd5bb5b936635e2670af06401a2651eb25f1e525d1e42631e65dd1105d51115d31125d10e65b80e72c001b2bb04f2b504e2b30447d70c27d90e17e10117bc0102b903f2b703e10a1087d51822bd02726705d261022000bc52be02701b2bb04f2b504e2b30447bc0102b903f2b703e10a1087d51822bd027bc40b52c121b2bf02210507877e0987670ac00026102200a20d1ad20b2022072007321657371ff05e15757934a92b2645cf1609811947d21ce52219b6d025f20f1c820915373515521114858816b58504941602140d08593a1b178d16a1b60031b50d36c90b651b15b7cb18b58618941102a40f03497811740b0bf9380425c607d9370630b00120af01978b0787742014130d74151055db1615d909f98d10298b1207de0a77dc05c1b303b52e0a652c0696d211e88a08f888020,
0x103e2610220002be00c1045300265240247e005e7d409a10401310703e10b0101bb0017bd094bc506e2bc0112100350002be00303e19392914f77a20425e01a26706a26301f78a0195dc03398e12a7e102653103e57635326508a78907b0ae0120b10639360495841657253524161ac73335152115a46d15f56203605e0373be0c871108bc1b00c50d014bc506e5cd14e5db16152f0a725d0272bc01121003597f0b198d0a97df17d7d118f96b0827bd0c72610220002be10700303e01a26307026705726501878e0da77e0170ae0120b10355e01235d003299219f98200d10601310509a7e50db7d502453508e52506500200900503f25f0406e30536d303b1b20440090046bb07f1bb001bc502f00703010b01050d0147bd0942bc01125d0272610220002be2100351f520d07520b05573406705800805b03c8de07c3bc02b3b917f2090c93b72342070ed3b522c3bf10705f01b58816b93a2815de17a9901997e31985332036e11b25830563bb0d61b40031b721a3670668800d95240247d400d58504998303241602193707b9350f35d10174131b640d1a478808a78602e77f01826401a26706a26301f5861894150d141102a40f03440b04778a0199380385dc0335db1615d909f98e12a98d0a998b02510601310505e7e102653103e0020091b91be0090043c101d21300505d0066bb07fc1b00c1bb001bc502f00703010b0101b115850d0147bd0940ae0122bc01125d0270b103500503f25f0402610220002be2101b20440587970885e80a499a06b7ed08c53d07a6eb12b1b40031b721a3670661b303b8800d96d20650020091b91be5240240090047d400d6bb07f1060131bb00110503dbc502f98303200703010b0105d10171b115850d0147bd0940ae0122bc01100503f0b103577f0280002be25f21004009174009220817f8ef0a83b809620d09720f0b33bd07c7310b28df03c2070ed3b522c05a0083bf10705f01b58305658504905922d9350f393707b57a05a5921b058816b58a12c78608678809041602126601a58618941102a40f03440d0a340b0f72650181b303b25f0882630fd93803893c1a992c04377e0174130d76d211e79605894416e93a28178c0be4151055dc0335e01235d00325240245e80a45de17a5db1615d909f98e04199219e98203d7d409a99a0f699017e1b91be98d10298b1201040130090047de0a77dc05c21300505d00610721f6bb07f52e0a652c069c1b00c3690071bb00188a08f888020881066bc502f36617300703010b0101b115850d0147bd0940ae0122bc01125d0270b10352610220002be21000503f01a26307026705726501878e0da77e01725f1f35e01235d00325bd07299219f98200d96f10b7e50db10601353508e10509a6e30537d50241b20035251041b91be1bb001bc502f00703010b01050d0147bd09400911c1b70481b502c1b10522bc01125d0276de02d2610220005312be0af00303e00a20f1d220d0f520b14920918e20719d71003605e03f53035088c1c036601c3631ef3650cd87d27505b1755730ad8771ee6ce0f257112456327058305693508156b0c491d0e89250c55921b057a05a9441a592c06c5e80a45d003299a06b98200d7972807ed08c77f0577d502453d07a5250653610eb35f1386eb08d6de11d6d303b6c81301b203e41602151b1fc4150ff26601a4111b34130df40b0bf26307925f0c040f16d40d16c26502e9290f993706377706d77507d9230a578703a9150dd0020095cd14e5db1615c90e95c71175d909f5c107352115a5b904c00521f97f0b198d0a997b18c97905f98b0259731017d118f96b0821060131050350090042130056bb07fc1b00c3690071bb001bc502f00703010b01050d0147bd0942bc01125d0272610220002be2100b103500a2110c820d09720b0fe3bf0bd3bd0613b508320f07620904620705b7400848d60ef72806852510405800800200900900421300505d00600521f6bb07fc1b00c3690071bb001bc502f10601300703010b01050d0147bd0942bc01100059357b5314172be10405e05a03f1f53b90af20d07520b0552090c93b72342070ed3b522c8e20ca7340673bf10705800805f01b58816b58618993a1b19380425de17a5dc03399019998e12a78d,
0x10b188c1c05db1615c71171b91be26301b98d0a997905f00900410601310b22050d0161050148fc2296bb07f52e0a654a0931bb00188a08f8691398a6210bc513436601c74e1b952c06936920a36520936317c36117b35f1bc3c101d21300505d006c1b0022be00c2610220008892bc2100af00504000a2090d820d07520b0552070547380fc73406705800805f01b5881fe7e21995850bb7df17d58a03958600e7e419f7e012a05b17599312399117a98f03320f1e357301e57102356b0295830155e10da5df0be5dd0194170357cd1197cb0ae7c51867dd09b78f07078d0fd78b01f21300505d006c1b0022be00c0002632101070af01b00805906805f03672905b71119d20600a2091d320d1d820b1d620f1df25e01a3be0772671cc2651b641202140d03f26301f25d06241102a40f03440b04778a0199380385dc03398e12a7e100e58720f57a00f7d400d98303205b1755d103e57301e57102356b0295830155630604170357cd1197cb0ae7c51867dd09b7bd0c721300505d006c1b00246b1a62be00c261022000bc453152d4142bc2101070af0401a426401a25f05125d0622671bf2631a126102200078b40d03f1b392914f77a20526201a2671c741002140d0a340b0f740f03e92c0434130d75cd14e5d909f26501825f02825d04597f0b198b02577e0172610220005d14164141070af03e1a226201a2671c326102200040f26425e25c03e0325d104398200d92d05a7d500f57b20f58603557301e57102356b0295830157cd1197cb0ae7c51867dd09bc1b0022be00c0004172101070af03503398e12a5dd0387e100e93912f2be00c0005864171070af03504993707b4160217880904150ff4131cc26601a41102a40f03426501825f02825d04540d0a340b0f72630fd93803877e01792c04378c0be0ae0120b10145db16198d1027de0bb5dc0335d00325de17a58402798e04198203d99017e2be00c261022000bc452f52d2bc21010501409120800a74009220b09c8ef0a83b809620f1af20d0973bf1253b53552072823bd1337332078e10bc05a00805f01b5881fe7e210f05922d58600e58a03957a00f59204a7e005e7e419a7d409a7ec1a021300505d006c1b0022be00c00058452f21010502702a41002193804240f1a240d1a178b01f26201a25f02877e0b45dc0334152084130df40b0bf26709026508a25d13198e0414170d29370637890bac1b0022be00c261022000bc45da52f52d2bc2101050b101409120800a74009220b09c8ef0a83b809620d09720f1af3bd1337332078e10bc58504993707b78809041602126601a2070ed3b522c41102a40f03426501825f02825d04540d0a340b0f72630fd3bf14193803877e01792c04378c0be0ae0120b10354151055db16198d1027de0a74130d75d909f98b1207dc05c05a00805f0b95a01541b11216d211e52e0a652c06988a08f8880208810663660277fa25274e1b921101105922d5dc03358600e58a0395d003252402457a00f59204a5de17a98e0417e005e7e419a98203d7d409a7ec1a099017e10401354a09310721f0040091b91be0090048a62106bb07f3690071bb001bc502f00703050d01410b0107bd09421300505d006c1b0022be00c2610220002bd00201102a41002193804240f1a240d1a178b01f26201a26708625f0285dc03377e0b44130df40b0bf25d13126502e98e0414151054170d29370637890ba78703ac1b0022be00c2610220005da5d852d2101050b10352306e21ae5340db89116836401c3611f88980de53c08c36319088c14a35f1156eb1666df0521b01735300267e005e7e419a7ec1a010401300900410721f6bb07f3690071bb001bc502f00703010b01050d0147bd0940003662bd00502703671108b56306005e03750d0147bd0943be0c8c1b0022be00c0002bd21101105a92c06c4160b477f02825e01a26301f26708626502e78a04278703a0b00120af0389391895870cb57b1974151055d909f98b1207dc05c52c0698880203661731b115805e0373be0c8c1b00c72835473427d25d0275dc0335300265d003252402498e0417e005e98203d7d409a10401310721f00400900900410b01050d0147bd0942bc0116bb07f3690071bb00100700bbc506e210035003,
0x15db1615c90e95d909f5bd07257709e5bb05098d0a997b18c98b02596f10b7d118f96d10010601310504d10b2208fc22954a21c8d706150d0163bc0978691396bb07f36702074e1b905f0443b50997350757241263690071bb0018890142110c83c101d21300505d006c1b0022be00c261022000bc43be2bc20d00504d01a26508a2630797890ba77706d2610220005da5c826625e25c0b104f1fc51a0b66c81301b20031b51ba1b10fa6c32856dd12851516952f09077507d76f0877890ba1b91be0b00121b721a0090040af03850d0165dc03336702093912f6bb07f5db1615c71175c107398e12a8890144160211bb00198d0a997905f9731017e100e2bd21f8691394150ff4111c740f1c340d1bf40b1b7bc505d2be00c00058641236826710700504e07b93604978809041602126601a4151b441102a40f03440b04726501825f02840d03f26301f25d06294416e93803877e01778a0190ae0120b104e53d0de52e1286eb1666dc0fa1b00031b50e08991f85200f11b30eb87c11f36001c36304f36504d5e80a499a0f64130d75d909f5db1615cd14e5c90e998b12098d10297f18d97b1187dc0157de0bb7d009e7cc01e35f0511b91be58203c5840bc5761275720a01b721a0090048e01338de07c05a00850d0163bc0970590fc8691396bb07f05f0443670205dc03358a0395d00323690071bb0012110c88890143b50997390c17241267200a198e0417e419a98203d05d006c1b0022be00c261022000bc43be2bc20d10500504d04d1b10fa6dd12852f09078907b9360494160214150ff26601a41102a40f03440b04726501825f02840d03f26301f25d06293803877e01778a0190ae0124130d70b104e5d909f5db1615cd14e5c90e998b12098d10297f18d97b1187dc0157de0bb7d009e7cc01e1b91be58203c5840bc5761275720a01b721a0090048e01338de07c05a00850d0163bc0970590fc8691396bb07f05f0445dc03358a0395d003257a00f5200f13671403690071bb00100700b2110c898e0417e419a98203d7d409a3b50997390c17241267200a187c0cd87810605d006c1b0022be00c261022000bc43be3652bc20d10500504d1151b00031b71721b51711b31381bb001000bc435f1b800805104d26607741602141102a40f03440b04740d03f4151b493803878a01994416e53d0de0ae0126eb08d0b104e1b20035201421b10526de14a53016f5cb14597d10e7ce2845742837223571b509d88d1904130d75d909f5db1615cd14e5c90e998b12098d10297f18d97b1187dc0157de0bb7d009e7cc01e1b91be58203c5840bc5761275720a01b721a0090048e01338de07c05a00850d0163bc0970590fc8691396bb07f05f0443670205dc03358a0395e01235d003257a00f5e80a43690071bb00100700b2110c888901498e0417e419a99219e98203d7d409a99a0f63b50997390c17241267200a189916705d006c1b00246b1a62be00c000bc43be3632bc20d10500504f0214111c740f1c340d1bf26601a25f1d825d1d74151634130df40b0bf26508a2630794170d29290f99370637890ba77706dc1b0022be00c2610220005da5cc5c852121020d1050b104e2355a10b956203674e1b9711043213005c1b0022be00c00021005f0441d220e00a20d0f520b14920918e20719d213005c1b0022be00c0007112100432355a10b956203674e15e71108b54a21c50d07e05e037bc506e0090c33be0c8c1b0022be00c0003662110401441b11bb54b15e74f0b95a023556203605e0373be0c871108b2100141b91be00900450d0166bb07f1bb001869139bc513436920a365209c1b0022be00c0008892bc00501401a26709026307925f0c026502e25d1567890ba77706d77507d78703a7690d05db1615c90e95c71175d909f5bb05098d0a997b18c97905f98b02596d10010601310501452e0a610b2208fc22954a09388a08f8a62100b00120af04052c06936601c36317c36117b35f1bcbc513436920a36520974e1b93c101d21300505d006c1b0022be00c2610220008892bc2100050140f06ce19c52116392914f1b60031b50d31b31301b11ed6c90b651b1e092335677a2047740c025e01a25d13126508a78907b9362082670ff41404053022b5cd14e97f,
0x10012110407cd1197cb0ae7c51867dd09b05d006c1b0022be00c000bc436626620b10700505c1688901ae36401c3610eb3631678980de6eb08d6e30531b20031b10fa6dd12852f20853412d93c1a993707b1b50ea5e012399219f7e503958b1ab8e71de5db16198d0a93ba02b3bd0613b70b053c1b48d60ef94416e57a00f5e80a47d400d99a06b9830327ed04a5d101735f0511b91be59308478808a77f01800900405800826401a25d1d525f1d641407750d01605b17526301b4170353b909c2bd21f8691396bb07f57301e57102356b0295830150ae01205f0443690071bb0017cd1197cb0ae7c51867dd09b0b10583b50c67410fe1b711b2110c83c101d05d006c1b00246b1a62be00c261022000bc43be36626620b10700505c15625c01a25f0c077507d5c711797905f26307926502e77706d78703a7690d05c90e95d909f5bb05097b18c98b02596d1002610220002661070b10580031b50d31b31306c90b651b1e09230a50b00120af06425d1d525f1d641736592816341407726705c5201421b10495c30a297510d5db16198d1027de0bb5840bc5773647c627a8e01338d31f656a15056e36356c27b4130d75d909f98b1207dc01558203c8de07c3bc0963bf05872536271c36171a27c7181515c711797918b7ca0235700ce1b91be05a0083b909c1b721a00900405f04450d0162110400590848691396bb07f3670205dc03358600e58a0395d003259204a3690071bb00188901420d04d3b50c67410fe71e16298e0417e005e7e419a98203d7ec1a005d006c1b00246b1a62be00c000bc42bc20e20b20610500504901a26501826301f77e01778a0192610220005dd5d126625e25c0af06416836401c8901ae3610eb6e30531b20031b51ba3632446c328587124351516976f1ec3670208890142bd0110031045341aa78e0da91c0c45c107397310c52405753006a35f05177e01778a0190090040ae01250d0160b10d28691395dc0335e01235d00324160213690076bb07f7c402998e04199219e98203d4150ff4111c740f1c340d1bf40b1b7bc505dc1b0022be00c00056f56b4122672101ba1b81b61b010500505c04993707b7880904160214150ff26601a41102a40f03440b04726501825f02840d03f25d0622630fd93803877e01778a01978c0be0ae0120b105c5163604130d75d909f98b1207dc01558203c8de07c3bc09658600e58a0395de17a7e005e7e419a99017e1040131071867c402956a15005a00805935f7332026c435e10b2208fc22954a1bb50d0163b909c8691396bb07f74e1b905f04420d0c120f07620705b52e1283690071bb0012110c83b50c673820b7280cf7181516dc0fa3c101d21300505d006c1b0022be00c261022000bc45dd5da5d15c25853be2bc20b1b100504935d26607741535c77127991f35b46b1a62be00c000bc45c25173be2bc2100b105c1678980de36201c6eb1663650cd36111f1b014287d0f153c12e35f0511b91be5210568ee0921b721a00900425d1d525f1d605a00850d0164171070590848691396bb07f05f04458600e59204a3690071bb0012110407e005e7ec1a07410fe05d006c1b0022be00c000bc43bf36620b1050050580214131cc4111c740f1c340d1bf40b1b726601a26320526501877e0b44151639290f977b27e5cd14e97f18d7d009e5761e98d21e80b00120af1412be00c2610220005214163bf25e25c10505b0561f11b40031b32741b12690006db1ba1b81b604f0953bd07c8df11a5301320b00128e20890af14105a0080590fc58600e58a0397e005e7e419a10401310704f10b2208fc22954a21c3be04d7261cb72412674e1b905f04450d0162110408691396bb07f3670203690071bb0018890147390c17350753c101d21300505d006c1b0022be00c000bc42bc20e20d20600504d35a52219b8d53596d01cf5792611b01425211e88d33587d315957709e7d118f1b721a05800850d01605b1758691396bb07f05f04457301e57102356b0295830153690071bb0012110407cd1197cb0ae7c51867dd09b05d006c1b0022be00c000bc47277253bf36610700504f01a26501826301b77e0170ae0120b104f26704e4130d725f1f325d1f25d003298200d7d500f57b0ef58706705800805b127,
0x150d0166bb07f1bb001869139bc513405f044c1b0022be00c00041736821020700504902b3bd0613b70b03bb0cc3b90af8d606f8e208905a0083bf1070590843b51d058600e57a00f59204abc513405f04474128773505472905b7e005e7d409a7ec1a03c101d05d006c1b0022be00c00041736821020710500504901c2081f53b70b03b50838d606f05a0083bf10705906858600e57a00f7e005e7d409a10401341602110704e4150ff4131cc4111c740f1c340d1bf40b1b726604d10b0107bd05920d08020b0cf5632393b90ec72907620e0491b91be1b721a00900405f04450d0162110408691396bb07f3670203690071bb00188901405d006c1b0022be00c000bc42bc20600501c03a78602e5d909f26401a98b1202631e325f1df25d1dc7dc0154170d25820b20b001205a0080af0640590685dc0335d003257a00f98e04198203d7d409a10401310705f10b0107bd05956323905f04450d0162110408691396bb07f3670207300b37290763690071bb00188901420e04905d006c1b0022be00c261022000bc42bc26620600504d04920a00a20d04d20901c1b91be1b721a00900450d0162110408691396bb07f3670203690071bb001889014213005c1b0022be00c000bc42bc20e20600504901a26301f26501825f02825d04578a01977e0172610220005dd5d12660af06400a20b04920d04d20901c1b91be20f05c1b721a00900441703526301b05f04450d0162110408691396bb07f3670200ae0123690071bb0018890140b1058213005c1b0022be00c000bc42bc26620610700505f1b84140214111a840f1a740b1a340d03f78a1093be1f53b71473b518a2090d873820c2071b57133694131b626401a20d08020b0cf25f1df25d1dc3b90ec729076c1b0022be00c26102200041626626220f0af05e05c01826401a77e01725f1f35d003298200d7d500f57b06825d1cd05800841703526301b05b1750ae01257301e57102356b0295830155bd0720b10587cd1197cb0ae7c51867dd09b96f10b10601310501c26705c10b0107bd05956323850d01686913905f0446bb07f72904605d006c1b0022be00c2610220003682102091ba1b81b600501c0de6eb1668991671b014236201c3670208890142bd3683650cd36111f7d009e87d0f157612772436752105625f0c077507d5c711797918b7ca0235700ce71e1520b001225d1cd53c12e0af1414171073be0962071b57132863b90a83bd0613b50838ee0928d606f05a00805908435f05120f20c20d08036900758600e58a03957a00f59204a0090047410917390d872904605f0446bb07fbc51e17e005e7e419a7d409a7ec1a005d006c1b0022be00c00050c2662102091ba1b81b610500501c0963b90a83bd0613b50838ee0928d606f05a0083bf10705908458600e58a03957a00f59204a7e005e7e419a7d409a7ec1a010401310b0107bd05956323850d01620f20c20d0802071b541602186913905f0446bb07f7410917390d872904671328610704e4150ff4131cc4111c740f1c340d1bf40b1b7bc505d05d006c1b0022be00c0003682672102091ba1b81b600505c2246d303b1b20031b50c92081f53b72341b121552405777e06c5d003298200d20d07520b0552070543b90af3b514d92d05a7d500f7340678e20ca3bf10757b22d58604e1b721a3670208890142bd21f51d1955151695111fa50f1fb1b91be77706d76f08776b1647690d00090040b001250d0160580080af0356bb07f05b1754160211bb0015c90e957301e5710235c107356b0295830155bd0725bb05086913905f0444150ff4131cc4111c740f1c340d1bf40b1b7bc505d97b18c7cd1197cb0ae9731017c51867dd09b96f10b96d10005d006c1b0022be00c00036826721010700504e04e4131cc26605c58706705800805b17557301e57102356b0295830157cd1197cb0ae7c51867dd09b10601310504910b0107bd0595631d105f04450d0162110408691396bb07f3670203690071bb00188901473505505d006c1b0022be00c000bc42bc20e20b2060050490d31b40031b31301b11ed6c90b651b25e8cd3663be05c71e1621b91be1b721a00900405800850d01605b1758691396bb07f05f04457301e57102356b0295830153690071bb,
0x152405778a01926606477e0175dc0335d003298e04198203d1bb001bc50140001050af00901c1207dc01598a09f58203c5d803a8de07c78602e3bc09626401a20d0c125f1d625d1d53b909c3b50c673820b20a02026301c3bf1358bf1365630607bd18396a04c5b80dd9141372670ff4140164170d205f0442110c350c00400800900500758600e58a0392bd0117e005e7e419a20f0762090466bb07f1bb00100700bbc5014c1b0022be00c2610220007292061050b105b0020161d725c01a26502e78703a5d909f98b1207dc01558203c8de07c05a0083bc09725f1d83b509905922d20c00a58600e57a00f4170d205f04420f0762090467e005e7d409a21300505d006c1b0022be00c2610220007293be26626221020a2061050b10200a120c00a20b11b1b60031b11c96e11ca5323737210a01b537293a1b157301e7cd1186e337178d0fd97a0e95c806d7760793bf1358bf1361b90ee1b311d5630606df11c7bd1835300d153412d96a04c93804293c0b820f1e35b80dd5dc0335e01235de17a4170d291413798e04199219e99017e2110c350c00478f07078b01f6bb07f1bb001bc5014213005c1b0022be00c0004152632082061050b105b00901c0214131cc4111c740f1c340d1bf40b1b72660773bf0162110c30080090050072bd01177e0b400700bbc5014c1b00246b1a62be00c00072941641420610505b00201604f1b72066da0dc52d1298df03c5830157dd12098a09f5d80d741202141102a40f03440b04793804240d1a178b01f26201a4151372671169150dd7671f90b00120af1415b904c96b1837bc0605621361b91f48be1356ce1ea50c0040080090050075dc0335d00325210562bd01198e04198203d26501825f02825d0456bb07f1bb00100700bbc50142be00c26102200077f7294163bf20610505b00201616198d1025da0637de0bb9360df58402741202141102a40f03440b04793804240d1a178b01f26201a26501825f02825d04577e0b44170d20b00120af0645dc0335d003298e04198203d10401310b2208fc22954a11452e37010701441520d26705d74e1b921106e00602f3c101d21300505d006c1b0022be00c261022000bc50141b641202126401a40d03f41102a40f03440b04725f1d625d1d578a01993803820a00a5dc03320d09798e12a3bd0613b50837e100e2090468d60ef58722d72806857a00f7d400d9830325d103e2070143bf0f820f05c26301b4170350580080ae01205b1750b105805f04457301e57102356b02958301541520d26705d21106e7cd1197cb0ae7c51867dd09b21300505d006c1b0022be00c261022000bc510701400f7d400d57b0689830320580085d103e41703505b1750ae01257301e57102356b0295830150b10587cd1197cb0ae7c51867dd09b10601310501410b2208fc22974e1b905f04454a11441520d26705d21106e00602f72905b3c101d21300505d006c1b0022be00c000bc520701402b3bd0613b70b03bb0cc3b90af3b514d8d606f8e208905a00805906805f04458600e57a00f73505472905b3bf0f821106e7e005e7d409a3c101d05d006c1b0022be00c000bc520710501401686936f6bb36e50c0303681341ba1e100602fbc40070002bc0050070214150ff4111c726601a26336d40f16d40d16c25f0c077924b9230a577507d5cb1455c711726508a97d10e25d1f25bb05096d03197918b40b0bf7890ba7ce2847be36c7ca0235700ce4130df9370635db16198d1027de0bb58420757428356436b0b00120af1413be02b3bd0613b70b03bb0cc3b90af8d606f8e208905a00805908458600e5d003257a00f59204a7e005e98203d7d409a7ec1a010401310704d4170493b51d074128773228272236a71e1967121b510b0107bd05956323705f04421104036702050d01686913973505472905b20601c8890143690076bb07f1bb0013c101d05d006c1b0022be00c261022000bc42bc0050070120af0640b105826704e5dc0335d003298e12a98200d7e100e7d500f58706757b06805800805b17557301e57102356b02958301505f0447cd1197cb0ae7c51867dd09b05d006c1b0022be00c00073472871336821010700504d0120b10580af03526704e10601310504910b0107bd059563237,
0x103b1b11218800d96d20655240bd0b00128d606f0af0645dc03358600e5d003257a00f59204a26702798e0417e005e98203d7d409a7ec1a020d08020b0cf1b91be00900450d04b0020006bb07f1bb001bc5014213005c1b0022be00c2610220007284163bf21010505b0090373be0c8c1b0022be00c00021105e0070072bd01100400000000200018396a04c7bc0605621365b80dd8be1359141373be02b3bb0cc41402f3b90af3bd0613b70b03b50838e20898d606f05a00805f0442110c30b00120af01c58600e57a00f7e005e7d409a05901610401310b03010702573505472905b20600050c0040080096bb07f1bb00100700bbc50143c101d05d006c1b0022be00c00000400200037657d37572a3747d70c205a0080590b771104305f0442110c30080090050075620592060002bd0117bc01000700bbc501405d006c1b0022be00c00010b0020300120b10580af0642670305d00325dc03398200d98e12a7d500f7e100e57b06858706705800805f0442110c300800905b17500500773505472905b57301e57102356b0295830152bd0112060007cd1197cb0ae7c51867dd09b00700bbc501405d006c1b0022be00c00010700202501826401a77e01725f1f325d1f25d003298200d7d500f57b02526301b0ae0120b10585bd0725bb05026703096f10b96d1001060002110c30080090050072bd01100700bbc5014c1b0022be00c2610220002060020001f95b904c96b0827661160b00120af0352110c350c0044160276bb07f1bb001bc5014c1b0022be00c00026710700903000a20b1d620d1d825e01a2650305d909f98b02540d03f25d06293803878a0195dc03398e12a2090467e100e72806858722d20f05c05800841703526301b05b1750ae01257301e57102356b02958301505f0440b10587cd1197cb0ae7c51867dd09b2110c321300505d006c1b0022be00c26102200057b2662061070090252061b604f6da0dc1b90ee52d25b6df11c9350f35300d141402141102a40f03440b0474131b678602e1bb001bc50140009395d841640c2650af00903022d58600e57a00f7e005e7d409ac1b0022be00c00010505901622d58600e57a00f7e005e7d409a10401310b0107bd0595630b705800805b00071104305f0442110c30080090050072bd01100700bbc501405d006c1b0022be00c0002061060020001cd20800a20f1dc25c01a26303026503141402f3bd0613b70b03b508325f03e8d606f20d08020b0cf7290162670274170d20b001257a00f0af01c7d409a10401310b0007fa1225a014b74e1b92110c30080090050072bd01100700bbc5014213005c1b0022be00c26102200020610605b0020000a83b80963bf1d44140b43bd0613b50838ee0928d606f74109172904620800a20f1df58600e58a03957a00f59204a05f0447e005e7e419a7d409a7ec1a077f028213005c1b0022be00c00041625f21020c20a20610505b03e0927410918ef0a820800a3b809620f0b33bf1357310b28bf1365830155630607dd1207bd1833bd0613b508398a09f96a04c8d606f5d803a5b80dd72901658600e58a03957a00f59204a0b001205f04491413700304b7e005e7e419a7d409a7ec1a00af01c2110c350c00478602e6bb07f1bb001bc5014213005c1b0022be00c00041526520c20a20610505b0090310963b90a83bf1358ee0928bf13674109156306020800a7bd18320f1e396a04c20d08020b0cf4170d25b80dd72901658600e58a03959204a0b001205f04491413700304b7e005e7e419a7ec1a00af01c2110c350c0046bb07f1bb001bc5014213005c1b0022be00c0004153bc3b63b426320610505b00903012952c0dc6db04f1b91f48df03c5830157dd12098a09f5d80d71b71926ce1ea41202140d1a16d314c52105641102a40f03440b04793804278b01f26201a5240bd26501825f02825d0453be07777e0b42670274170d20b00120af01c2110c30080095dc0335d003200500798e04198203d2bd0111bb00100700bbc5014c1b00246b1a62be00c2610220008d741410505b00202f0ff4140214131cc4111c740f1c340d1bf40b1b700041626702727f5331ca78c0be6e01c95de17a1b00031b311d1b519199017e1b90ee1b71926df11c6d314c53006a,
0x17e100e58722d57a00f7d400d9830325d101053101120f05c21100705800805f00b05b17557301e57102356b0295830157cd1197cb0ae7c51867dd09b10600921300505d006c1b0022be00c2610220004162662620af01016e9451b45e80a499a06b7ed04a5930847410fe20a00a20d0974140773bd0613b522c3bf0bd8d60ef2bd3797e100e20904620705b58722d72806853d07a52506520f05c57a00f6eb08d6d303b26301b4170357d400d1b20030ae0129830321b70481b502c1b10520b10585d10106de02d21100705800805f00b05b17557301e57102356b0295830157cd1197cb0ae7c51867dd09b1060091b91be00900450d04b0020006bb07f1bb001bc501421300505d006c1b00246b1a62be00c00053126601101826401a25f1f325d1f277e01726301b0ae0120b105821100705f00b5bd0725bb05096f10b96d1001060092610220005d126601008b2100447100365630607bd0c710600950d04b0020006bb07f1bb001bc50142be00c00005f00b1441b11bb54b15e36510674f0b98791405a023536604056203671108b21004405e0091b91be00900450d04b0020006bb07f1bb001bc50142be00c00010600901010a0137bd0591050165630b771104305800805b00921100705d006c1b0022be00c00010605e0090d53be0973bd15c3b524d20c00a20b1d120923820723720f2398be0d45620597bc01010a01310500971104321100750d04b0020006bb07f1bb001bc5014213005c1b0022be00c00010605e05b0090ec20e00a3b81f52090c91b40031b721a2070ed3670661b11218800d91b303b6d20655241e792c06c77f01d26301f25d06278a0429390d14140772bd0263b70b03b508353101c8d606f20d08020b0cf72900b2670274170d20b00120af0115dc03398e0417e005e5d003298203d57a00f7d409a3bf0092110071b91be00900450d04b0020006bb07f1bb001bc5014213005c1b00246b1a62be00c00010505e05b00902825e01a26501826102200077f26626225c01d07026201a25d04578e0b893d12d26501877e06c92d1e74140772bd02425f03e5e012399219e2670274170d253508e5250650b00126e30536d303b0af0111b20032070ed5dc0335d00321b70481b502c1b105298e04198203d7d409a6de02d1b91be00900450d04b0020006bb07f1bb001bc5014c1b00246b1a62be00c2610220005313be21020c20a10505b01c0031b303b1b70481b502c1b10526d20656de02d52405753006a26601a26301f26501825f02825d04578a01977e0171b91be00900450d04b0020006bb07f1bb001bc50142610220005dd5d10af0110031b70481b502c1b10521b30536de02d6e208e5300d153412d41402140d1da4131db41102a40f03440b04793c0b893804278f07078b01f2620203bc0973b50990b00120af06420c00a20b00b20f0765dc0335e01235d003298e04199219e98203d3bf00921100726702720904620705b1b91be00900450d04b0020006bb07f1bb001bc5014213005c1b0022be00c00072941610505e05b00b0031b30531b502c1b10526e208e6de02d53412d5300d193c0b893804278f07078b01f26201a26502e78703a5d909f98b1204140772bd3787dc01558203c52d3778de07c6db04f3bc09658a0397e419a25d1d51b711b3b909c3b50c620d0c173820b0b00120af0645dc03358600e5e01235d003226702721100798e0417e005e99219e98203d3bf00920f07620705b25f1d61b91be00900450d04b0020006bb07f1bb001bc5014c1b00246b1a62be00c26102200072941620b10505e05b00b0927410fe20a00a20d0c17381dd8ef12e8e71fd53d07a53508e6eb08d6e30531b20031b70481b502c1b10526de02d5301328e208973500b59204a7ec1a020f07620904620705b72800941710758600e58a0392110077e005e7e419a1b91be00900450d04b0020006bb07f1bb001bc5014213005c1b0022be00c0003bf10505e05b00900a20f07620904620d07520b055207054213005c1b0022be00c00073572921000b0b25830157dd12098a09f5d803a78602e26401a2631e325d1dc7300b320e00a2090917400928ef12e53d07a6eb12b25f03e2070547340898e313253102d6df02c1b40031b721a3670661b3,
0x10a45e91a599a06b9451b07ed04a5930847410fe20a0053bf1fd20d0c12090d88e61ab7380fc58a00a79728053d07a53508e6eb08d6e30531b20031b70481b502c1b10526de02d53006a78a00e58700d0b00120af03541602726601021100705800805f00b05b17557301e57102356b0295830157cd1197cb0ae7c51867dd09b1060091b91be00900450d04b0020006bb07f1bb001bc501405d006c1b0022be00c0000001235e10b899219f93d12c7e503978f1aa53508e6e30531b20031b70481b502c1b10526de02d53006a78a00e58700d0b00120af03541602726601021100705f00b1060091b91be00900450d04b0020006bb07f1bb001bc50142be00c00058a00a0ec3b81f520e00a3b522c3b722f2071461b20031b70481b502c1b10526de02d53006a78a00e58700d26601021100705f00b35f0511b91be00900450d04b0020006bb07f1bb001bc5014213005c1b0022be00c0003be20c20a2080050c91b40031b71552081f53b72341b303b1b12156d206552405777e06c5d003298200d92d05a7d500f3b90af3b514d20d07520b05520705457b22d3bf1078e20ca73406751d1955151695111fa50f1fb77706d76f08776b1647690d00b00120af03541602726601021100705800805f00b05b1755c90e957301e5710235c107356b0295830155bd0725bb05097b18c7cd1197cb0ae9731017c51867dd09b96f10b96d1001060091b91be00900450d04b0020006bb07f1bb001bc501405d006c1b0022be00c00058700d0335dd04298e12a93912f7e100e0b00120af03541602726601021100705f00b1060092be00c00078a58600e01026301b4170350ae0120b105821100705f00b1060090002660101d820c00a20b1d625e01a2651b64120214150d141102a40f03440b04740d03f25d06220904620705b93803878a0197280685dc03398e12a]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4294766592 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4294766592) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4294766592 12 c_Sw_m5s4_4294766592 (by decide +kernel)

theorem lb_m5s4_4294766592 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4294766592 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4294766592 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4294766592

def f_2 (x : Fin 5 → Bool) : Bool := (4294766592 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294766592

def f_3 (x : Fin 5 → Bool) : Bool := (4294897664 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294897664

def f_1 (x : Fin 6 → Bool) : Bool := (18446744043628003328 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294766592 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4294766592

def f_4 (x : Fin 6 → Bool) : Bool := (18446744060807872512 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨1, by omega⟩ false ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938462891525259671795400704 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [9, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98851__k8

theorem PEqualNP.Outside.V_meta_98851__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525259671795400704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525259671795400704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98851__k8.upper, PEqualNP.Outside.V_meta_98851__k8.lower_0⟩
