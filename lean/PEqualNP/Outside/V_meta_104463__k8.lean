import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104463__k8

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

def f_m5s3_4294443008 (x : Fin 5 → Bool) : Bool := (4294443008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294443008 : List ℕ := [0x100000000000000000000520000000000000000000000000000000000310000000000000000000000000430000000000000000000000000102d96bb55a6d0008cc622f168a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000000000000890000000000038c0000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016cb55a48c00000e002380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000001900042978920030aa5500000000004b0029d4c0000000000000000ac00000000000002066600178000000000000000960004e0000000000000000000000000000000000000000000000000000000000568000000000000000000000058800010b8500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051c00000000000000000000000000000000000000000031e8000000000109000000000000000000000000000000026200000000000840000038000cc220c0802c140072000562a250a4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075cd800000000000000000000000000000000000000000000000000000000000000000ea002b95a009a001768d4620d7400000000000002c0000000000ce8430000b800000030000004440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186000000000000000000000000000000000000000000000000000000000000000000000000c28000000000000000000000000000000000005f000000000000000000308000064b1d8cc5e2b1a00b264720ddc7800000000000000000000000000000000000000000000002960000000000000000000000000000000002c600000e93c000057400000000000000000000000000000000000000e900154fe00b116084546000000000035c0000b0b99be009e0000000005125e0000000000000000000000000000000570000000002c153a7d0e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294000000000000000000000000000dc9680000000000000000000000008d80243208fc7a3a790f86c060f18014103e,
0x100000000000000000000000000000000000000000000000000000000000017000341940000120b6b700001980000000c6cb0000000006dd3a2800005d5700000334a0af73acc011000002577b000000000000000000000000000000000000000000000000000000000000000ad8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183000000000000000000000000000000000000000000000000000000000000000a48000000000000182000000000000000000000019200000000000875e4000000000000000003020000000006d7e0000000000e400de000000041003c00000000000000000000000000000000000000000000000000000000000000000000a6800000000000000000000000000000000000000000000000000000002cc00001940000000013a00af80000000000000000000000000000000000000000000000000000000000c300228000000000ba4d70ba1c40029800009c00000000000360000000595c071001a67a000000000c20000000000000000000000000000000000000000000000000000000057800000000000000000000860000284e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053000000000000000000000000000000000000000c10000000009f8000000000000000000000000000000000000023400000000052001880000000008c00001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000035004c8000000405fe0000088004c004160600000007a00000000000000000000125d2740052a4922904f801040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fe0000000010400000000000000000000000000000000000000000000000000000000000000000000000000002fc0000000000081000000000000000000000000000001da00000000000004000000be800000000000000000000dc000000000000000000003580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036800009b80000000000000000000000000000000000000000000000000000000000006325400d200435a2009513a50cf6700000006c802240000000000045d9cfb78bbdda6a00628000127934964800000000000000000000000000000000000000005640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b25972006b4ec00000000000000000000000043c000000000000018854000000000000000000be1a591dcec74390000000000000000000000000000000000000000000000000000000000000004e0fcbe5faf578686aa3cf88e00001596f002aedcd3b6dc400000000000004da5d30994d002ad55aa54aa3504a24e45065241c4773b93e068780101000007b8781c0700001f417100fc002538004001300000000000000000000000000000000000000000000000000000000000000000000000000000000019000000000000000000000000000000000000000000000000000006800000000001ec120000000001e00000000005000fb000003a00003d40000000000000000000000000000157000000000001640000000000000000000000000000000000000000000014400003d00000000000000000000000005140000000014000003cc8e0000000007300001e47a00001e2067f001fa190000000000000086000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062400000013d1000000000000000000000000000000000000000000000000000000000000006e00003bc0000000b4760000001dc0000000302e00000000089800ae00000010000000b2722100000000000001d82694800000000000000000000000000000000000000000000002b00000000000000000000000000005a000000000000000000000000000000000000000000000000000000000000000000000000000014600000000000000000000000000000000000000000000000000028c000000000000000000000000142000000000004380000003d80000000000000003a8000000000000000005e954000000000097c800de0000000004500000006c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003500000004fb1000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294443008 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294443008

def c_Sw_m5s3_4294443008 : List ℕ := [0x100207501e2fb0be2fd0bd2ff07d2f90bc2f70bb1b005930301d98703300093241b41841340b3f33000590040ab0170ad02576104b60a0263540142020022050582070712010a61ff0a51fd0a71fb0a30b10366120774c200c4c00114bb01c2090010af0037f00009db0f000093241b41841340b3f33001b00590596020b00ac0040ab02d61104a4c00114b30580af0037f00009db0f000041840b2050b005800220100b1fd00a1fb0095ea0082070190b00f63540142050842030481ff06049b0052090017f00009db0f000093261241b3001b007712b20400220302660b0762070712010a61ff0a51fd0a71fb0a30b10364c200c2090017f00009db0f000070c70761341300907600e1ad0831ab05f1af0ba1a90821a70b91b10b85b80b75bd0b605c00705912a46902375d02060c02e20200220504a41912946708175b12830001e2ff1272fd1262fb1252f91242f712305706246c02176001761002d3560300aa0042070712010a61ff0a51fd0a71fb0a30ad02530301d1b300d05b0069870334c00114bd0134bb01c2090010af0037f00009db0f000070c70760b0b00090761222a401a2a31212ab0b52a90b42a70b369206100403d2ad01600703e5430739330240003f315c15300800207512015a02f15911f15711e15511d15311c00054315c0730783530b135107634f07534d07334b07135501935705e3590779db0f00002070b00710070570b205903546808005d01548501b20600220100b1fd00a1fb00962901860c07f5ea0080b00f62030481ff0605d40495b905f05b0069870334d80124bd01349b0052090017f00009db0f00006122041ab0f70783550193530b135107634f07534d07334b07135705e2060022030482010a61ff0a51fd0a71fb0a33590772090019db0f00006122040b00f611b6290180b00040ad0590ab03a6020b061305d4d80124c200c4b30580af0037f00009db0f000043141a40b2050f511a54511900403d00305c56b07e00041b3f41530080060f41182aa01a2a91172a71162a51152a31140006d02ac0f311346b03c75f11270a1115ba0af1a800e1a705b5b90ae46902375d02b0ac0040ab02c76303446f05a5bf0f11b107d70807c1b300d9870334c200c4bf03b4bd0130af0037f00009db0f00003572ff1ae1ac1aa0b00570f200e1a90ad1a70ac1b300d9870330005bf1b01ae1ac1aa0f11105b610f1a800e1a710e05c00705910d05704770f10c6ea10b1af07b1ad0ab1ab0aa1b300d05b00698703300046f46644a2f92f61b00a80a661002d0aa0040ad05960210a4c00114b30580af0037f00009db0f00002010b00a60a561002d0aa0040ad0596021094c00114b30580af0037f00009db0f00001ff0b00a50a861203a0aa0040ad07a5f01084c200c4a10460af0037f00009db0f00001fd0b00a70a761203a0aa0040ad0a95ec1074c200c49d0790af0037f00009db0f00001fb0b00a300220302e1fd0a81fb0a72010a61ff0a560d02061203a61002d0aa0040ad02b75c0a43520783551060b10085eb0f53510f434f0f334d0f234b0f13571052070a32050229320334c200c4c00114bd01349b0053590772090010af0037f00009db0f00009870330222040022070a393203320301020100b1ff00f1fd00a1fb0092090019db0f00009875eb0f500220301020100b1ff00f1fd00a1fb0095ea0080b00040ab0177611040ad0a274a1032050229320332070764c00114ab0a149b0052090010af0037f00009db0f00009873510f400220301020100b1ff00f1fd00a1fb0095ea0080b00040ab0177611020ad0a07421012050229320332070754c00114a309f49b0052090010af0037f00009db0f000098734f0f300220301020100b1ff00f1fd00a1fb0095ea0080b00040ab02c7631000ad07473e0ff2050229320332070734c200c49f07249b0052090010af0037f00009db0f000098734d0f200220301020100b1ff00f1fd00a1fb0095ea0080b00040ab02c7630fe2050220ad02b93203320707175c09e4c200c4bd01349b0052090010af0037f00009db0f000098734b0f10fd7ee0fc4460fb7ed0fa05a0f97f100549a0f841407000606f9320339860f70ae0f67f30f57eb0f47e90f37e70f27e50f17e30f00009db0f0,
0x19324682aa1550b000506407a0ac0040ab0875f013f61b0634230643f813e2040022030ae6c30652070712010a61ff0a51fd0a71fb0a35730395480db4ca0314a10462090010af0037f00009db0f00009324682aa2a71550b000506413d0560070590da05d0b146b03c7170d970a0d847605046c02175f05630007876a04e7600170aa0043560304180524160d74230640ad0252070715730395680535660d66c306560e05560a02605b0069870334ca0314c00114bf03b4bb01c0af0037f00009db0f00009324682aa2a72031550b00050ae00e1af02a1ad0291a90281a70275d50350580070570386e703f3000141b107748501b05d0154460373550192060021ab0f720503220301020100b1ff00f1fd00a1fb0096130366290185ea0081b300d05b0069870334d80124c200c49b0052090017f00009db0f00009324193f235234a0b10ab00705906b05703872406a6e703f3000141b107748501b05d01544603735501920600220503220301020100b1ff00f1fd00a1fb0096290185ea0080b008a4300402a50936d00f300904c4180522ad0162a309257303956b05456805305b0069870334d801249b0052090017f00009db0f000093275d3f215500508a0b52aa01a2a90b42a70b30006932ac2a42a20aa01a2a90882a70656ba0896c20642ab06941a05d4220636b50682040024150b020302e60d02061a08761203a0aa0040ad02b2070712010a61ff0a51fd0a71fb0a34ca0314c200c4bd0132090010af0037f00009db0f000075d57256a2ac2a42a20b000508a0200aa00460c0b00b108a0ad02b35109134f09034d08f75c08241413c41805200403d0090513f30755680bf56413b00703e5430739330244bd0130af0037f00009db0f000015c15300207500e1af02a1ad0291a90281a70275d50350580070570386e703f3000141b107748501b05d0154460373550192060021ab0f720503220301020100b1ff00f1fd00a1fb0096130366290185ea0081b300d05b0069870334d80124c200c49b0052090017f00009db0f00009324193f235034e34c0b108a0234680803560d520600220513a20301020100b1ff00f1fd00a1fb00960c07f5ea0080b00823551394bd01349b0052090017f00009db0f000075c41941508207c05d0b147605046e03446c02176a04e76202c7600170aa0040ad13846902335603060c0b02070719870334ca0314c200c4c00114bd0130af0037f00009db0f000075c4194150b008207c1b107700047746f46d46841505c07c1373000779870330001b105c07708a7090ae05600730001e05904f2ff0672fd0d42fb08e2f907b2f708d5b80661ae07c1ad08c1ab08b5bc08230301d05b00698703300047746f46d4684151b005c07c1362fa01e2ff07c7160d35c713530108a7090cc2f90d21a800e1a705b2fd0d12f70d05b904f70e0cf05800705705a5bf0f130301d1b300d05b00698703300047746f4684151b01ae1ac1aa05c07c0ab1ac00e1ab0aa2f801e2f71341a908230108a2ff07c1af0661a705b2fd0ce2fb0cd7090cc5b904f70c0cb0580070570ca30301d1b300d05b0069870330005bc46d4684151b005c0820ba1ae00e1a70b91b11331ad0831ab05f5b80b71a90825bd0b61b300d98703300046d46841905d0b11322040022070712010a61ff0a51fd0a71fb0a320302e2090019db0f000060c4150b00b01313540142050f541b0896bb0882a801a2a70656c20642ad01642207876202c1b10774c200c7f00009db0f000093257256a43140b3002aa2a42a20ab0050a91305ed0a92040022070712010a61ff0a51fd0a71fb0a32030260b108660b0255f107a4bb01c4a104649d0792090017f00009db0f00009323f53000ad07d12f3540142050631b107776a04e61a0874ca0317f00009db0f00009324223000ab0780be2fa01e2fd0bd2ff07d2f90bc2f70bb30301d9870330003001b10770c90580070570c846f0c705d01544c0c620600220100b1fd00a1fb0095f00865ea0080b00f62050842030481ff06061307670e0c57060c46ed0c370d04d30005941a0c24120c13f90c041904c40a08500807556312e55b12d54812c93302456b07e5680bf05b0069870334a104649b0052090017f00009db0f00003f315c153,
0x10052090017f00009db0f000015c0020240b81b000e1af02a1ad0291ab0491a90281a70275d504405c05946902346b03c48404335504b46c02175d02075f0567780427600170aa0040ad02560e05560c02e60a0262020022050583560302070712010a61ff0a51fd0a71fb0a31b300d9870334d80124c00114bf03b4bd0134bb01c2090010af0037f00009db0f000093243042241840b0b000903d0b060d0200aa0040b10520ad02b35109134f09034d08f42015e75c0824140df40d15d4180e000803d00504057115c5650e555c15b00703e9330245690574bd0130af0037f00009db0f000015c15900202b00e1af02a1ad0291a90281a70275d503505800705715a4601597011586041573000141b107748501b05d0153550192060021ab0f720301020100b1ff00f1fd00a1fb0092050956130366290185ea0081b300d05b0069870334d80124c200c4b515649b0052090017f00009db0f000093242140c35034e34c0b100905200705906b05703872406a6e703f3000141b107748501b05d0154460373550192060022050323f306120301020100b1ff00f1fd00a1fb0096290185ea0080b00526930aa40a0e42a71552a51542a315355a1524300406d00f32ad0165430739330245690575650e505b0069870334d801249b0052090017f00009db0f000015c15900504000705906b05703872406a6e703f3000141b107748501b05d01544603735501920600220503220301020100b1ff00f1fd00a1fb0096290185ea0080b00522a71513f306140a0e443004000403d0090486930aa2a51502a314f5650de55a14e6d00f32ad01600703e54307393302456904105b0069870334d801249b0052090017f00009db0f000015c15700204800e1b10e31af02a1ad0291ab0491a90281a70275d504405c05946b03c48404335504b46c02175f0567780427600170aa0040ad02560e05560a02620200220505841905346902375d0524300406d00f33560302ad0162070712010a61ff0a51fd0a71fb0a31b300d9870334d80124c00114bf03b4bb01c2090010af0037f00009db0f000093256856440b2a62a42a20b00050520af1a800e1a705b5bb14d1ad08c1ab08b5bc0cb1af0665b904f05800705706270d04d3000141b10771b300d05b00698703300093246d46a46841835420405c0590692aa01a2a90e26b50686b80e141508200075c5684192ac2a62a42a20050530e22a801a6b80e12ab06941804a6b50682040024150b020302e60d02061002d0aa0042070712010a61ff0a51fd0a71fb0a30ad02b4c00114bd0132090010af0037f00009db0f000075d5682ac2a62a42a20b00050520200aa00460c0b00b104842814c3fd14b57914a54c1490ad02b35109134f09034d08f75c0824180e04140df5690415650de4bd0130af0037f00009db0f000093215700904800e1af02a1ad0291a90281a70275d50350580070571486f11474501465f41453000141b107748501b05d0153550192060021ab0f720301020100b1ff00f1fd00a1fb0092050956130366290185ea0081b300d05b0069870334d80124c200c4a514449b0052090017f00009db0f00009324293fc35034e34c0b10090480c80560070590c944c0c65f008646f0c705d01520600220100b1fd00a1fb0095ea0080b00f62050842030481ff0606130767060c46ed0c370e0c570d04d3000594120c13f90c041a0c241904c40a0853f205100803d00505256805356314355b1425480db00703e54307393302456b05405b0069870334a104649b0052090017f00009db0f000015c1550020460644690233560302070710b10ab3530a434b09e2ab0696b506841508275d08a3f30616930aa2a50934180522a30920090dd4300406d00f32ad0165430739330245800dc56805398703300015c1550050520da70a0d805800705704770f0943000a905d0b146b03c46e03446c02175f05676202c7600170aa0040ad02560e05560a0262020022050f541b08940a1416bb0886aa1404160d72a801a2a70645660d62a509343004000904c6d00f34180523560302ad0162a309257303956b0545680532070712010a61ff0a51fd0a71fb0a305b0069870334c200c4c00114bf03b4bb01c2090010af0037f00009db0f0000,
0x10050af0037f00009db0f00001b01ae1a60b000d18b1ac00e1ab18a1a91891b300d9870330005971b01ae1a601103915402f15309d57209c42206361a18876b0504771875c70ea1aa00e1af01d3010942fd0d11ad0e91a90ad1a70ac2f90a870e0475be05a46e0342f703646708144b0ec7620ee05600705901775b0eb73f0740ac0040ab03a61305d41b05c56b03515905715704156809b2040134180111b107715b01a00202415d01f9330223560301b300d05b0069870334ca0314c200c4bb01c49f0720af0037f00009db0f00000b005c00c01e2ff0672fb08e30301d9870330003002fc2f82f61af05c01d02146d0627600ed70d04d0560070590170ac0040ab02d30001e2fd0d42f907b2f708d61104a2ff0672fb08e1ae0201b107720401335603030301d05b0069870334c00110af0037f00009db0f00004180b005c0111861a600e1a90d215602f1590e81550541530f42f801e2ff0f256a05c41a05d6120ee76303446f05a5bf0f11ad08c1ab08b3f507d2fd0ce2fb0cd5bc0ca30104d70c0622f703646c0210560077600ed0590170ac0040ab02d61104a2040131b107715b01a0090513f304500202454307315d01f00703e93302235603030301d1b300d05b0069870334c200c4c00110af0037f00009db0f00004181ae0b005c0201851ac00e1ab1841a71835a718259f1815991801af17f45717e44f17d44917c1a917b5b717a74b0a27430a073d17959b17846708144b0ec75b0eb73f0743560301b300d9870334bb01c4ab0a14a309f49f07249d0797f00009db0f00001b00ad05901704b35405941909b56903d46b03c46902330002b47605076a04e46e03476202c46c02176001775f05675d0200aa0040ad02560e05560c02e60a02620200220705e2010a61ff0a51fd0a71fb0a31b107700202415d01f9330223560304ca0314c200c4c00114bf03b4bd0134bb01c2090010af0037f00009db0f00002040b005c01302f15503915309d57209c4220d97160d35c70ea1aa0f11af0661ad0e95be0cf5b904f05800705704770f09441b05c1b107756b03515905715704115b01a00202415d01f93302205b00698703300056947746f46830105c03d07e15202f1570411590e815505415b01a15d01f93302200056b56903501a2ab09a2a90962a70972a50982a30990090513f30450020245430732ad01615d01f93302200015b01a01a2ab09a2a90962a70972a50982a309915a02f15503915309d57209c42207815905715704156809b41804b7600173540140090513f30450020245430732ad01615d01f9330224c00117f00009db0f00003002041b00ab02b07c05d0b14180e741407046902347605046e03446c02175d02076a04e76202c7600170aa0040ad02560c02e60a02620200220705e2010a61ff0a51fd0a71fb0a30b102b20502200606f3560304ca0314c200c4c00114bd0134bb01c2090010af0037f00009db0f000093302200e1af02a1ad0291ab0491a90281a70275d503505800705702b1b107748501b05d01520600220301020100b1ff00f1fd00a1fb0092050226290185ea0081b300d05b0069870334d801249b0052090017f00009db0f00009330b102b00220703720301020100b1ff00f1fd00a1fb0095ea0080b00f21af0672fe01e2fd1772fb1762f91751ad0831ab05f7080e605d1745b80b24681734470386e702b75c0823011722f70361b11714180e741407020502200606f35603030301d98703349b0052090017f00009db0f000093305702b03d2060309870330003560300d50b007100035620703d17005d16f5bf0f11a600e46f0471af08d1ad16e1ab16d1a916c70f0d01b300d9870330002f71b005703616b2fe01e2fd16a2fb1692f91682f716730301d9870330006e730002b00e1af02a1ad0291a90281a70275d50350580070570e67091661ab0f74680803000141b107748501b05d01535501920600220509561303660c07f20301020100b1ff00f1fd00a1fb0096290185ea0080b003d4310dd42316541904c41516440a08558016357216256816156416055b15f00809a2aa01a2a30992a50982a70972a90962ad01693302415a02f15504615307515704815902b1b300d05b0069870334d80124c200c4bd01349b,
0x100705906b05703872406a6e703f30001448501b35501944603720600220503220301020100b1ff00f1fd00a1fb0096290185ea0080b000c1b107705d0034300ef5800133f30456d00f30020245430732ad01615d01f93302205b0069870334d801249b0052090017f00009db0f000000001520600220503220301020100b1ff00f1fd00a1fb0095ea0080b00041b10033f304500202454307315d01f93302249b0052090017f00009db0f000005d00300d1a700e1af0110001b00b000400220503220301020100b1ff00f1fd00a1fb0092070155ea0080b00040ab0420ad06e77904373a06d48504444606c5d40e35971914300ef5800133f30456d00f30020245430732ad01615d01f9330223560304d801249b0052090010af0037f00009db0f00001b105d00302f15919015718f1550dc15318e15b01a15d01f93302200058001302a5d50444840437780420aa0040ad06e73a06d44606c59718d05c00c3560304d801249b0050af0037f00009db0f00001af0b00110275d50444840437780420aa0040ad06e73a06d44606c59718c05c00c3560304d801249b0050af0037f00009db0f00001a70b000e00e1ad0291ab0491a90285d50444840437780420aa0040ad06e73a06d44606c59701105c00c3560301b300d9870334d801249b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294443008 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294443008) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294443008 12 c_Sw_m5s3_4294443008 (by decide +kernel)

theorem lb_m5s3_4294443008 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294443008 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294443008 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294443008

def f_m5s3_4294506496 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294506496 : List ℕ := [0x1000000000000000000000000000000000000000000000000000000000000000005840000a500000000000000000000000000000000008c800000000001260096cb2572a948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b40000000000000000000000000000000b5000000000000000000000000000000000000000000000000000000002ea00005d2e60053000ea0000000013b004d40000000000000978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d25c0000000c87d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b8000000000000087000003d0032000000000000005c8006800000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021800680f000000031d8c0086800003b628018800000000000a280000000000000000000288000000000000000000002800000330000000000000000000000000000000000000000000000000000000000000000000000000000000006e8000000190000000000000000000000000000000000440000000000c4000000002de00000000000180000108289dc30170b0542800890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc4863e00000000000000000000000000000000000000000000000000000000000000000004823c0061800e25a91000000000000000000000000000002a40000002a20000002b80000000000000000000000000000000000000000000000000000000000000000000002ee0036964b00000000ae70231bcdc0000000013e0058c000000000013d00002bc0000000007a000000000000000000000000000000000000000000000000000000000000000000000000ad800000000000000000002ba0000000000000564000000000000000002b4000051d30974b255280072b91c6e2708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fafa00000000000000000000000000000000000000000000000000000000002ead6000000000000029400006780000003b00000000000000000000000000000000000000000000000000000000000009bb319600291745438148000000000000000000000000000000082000000000000000000000000000000000000000000000000000000a48000000000000000000000000003380000000000000b8801b96e6daa14e920497006100581c360d,
0x1000000000000000000000000000000000000000000000000000000000000000002700000000000061000024e00888000056000000000598000000000000000002caa0000000000000000001580000000000000000000000000000000000000000000000000000000000000000000182000026c010f0037c8ac2000024c0088001164400000000000506c800000000000000028160000000000000029c7e0000000000000000000000000000000000000000000000000000000000000000000000000000001570000000000000000000057c0000000000000a6554000000000000000002ac000000000ca790023a000041a0f6800000016773194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8000000000bb000000000002900000000000000005a48e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000005c90e3700000e800000014648000000000510000000000000000004cc000000000000000000008300000000000000000000000000000000000000000000000000000000000000000000000000000014800000000000000000000000000000000000000334000000000000000002e0000000000da330000000002827800002bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086000000000000000000000880000003f40000000016a000000000000000000005a000000000000000000001b000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000026000000000003e5ee0000084000080801f600000010200000000000000000000400000000000000000000009e000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000001ae000000000007d00000006b0000000000000000000011200000000000003e000006a80000000000000007b000be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e00000003980000000000000000000000000000000000000000000000000000000000008d0000072000000000000000128000000000000016200000000000aa001600000002a6000000000000000000000000000000000000000000000000000000000000000000000000008db80aa0000264000000230b6006c8000000000000165000000000000000162000000000a68000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e00000000000000000000000000000000000000000000000000000000000000000005e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008598800000051800000000000000046229178b4540000004e8000081800000000000000000000390482a411e8e468fc0000000000000000000000000000000000000000000000000000000000000d8864220900a8c05faf97abc2612c724a92c92469f4f2680000000000000000000000005da7336990014331004c000ff7f4000800003b86a91010180000768201e1a00001e02c0504c000078804002b0000000000000000000000000000000000000000000000000000000000000000000000000000000002480000000000000000000000000000000000000000000000000002f0000000000000012000000000128000000002a4000000000d60000000000000000000000000000000000000000000000006000000000001d80e00001d6003c8000000001e00000000002200003a80000000000000000000000000000000000003e00003a5a20000000001900001d01d00001ce057a3cdea6300000000000001587b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec000000215560000000000000000000000000000000000000000000000000000000000000000000000000000211550a00002cc0000000404e000000000000bd6e00000000000000029eb600000000000000d80000000000000000000000000000000000000000000000000000000000000000000000a6000037800000008c750900001140000000484d0000000006a00286000000000000034c014200000000000000d4283f800000000000000000000000000000000000000000000000000000000000000000000000000d22e0000000000000000d20000000000000000003409e96000000000000019c5a0000000001e77801923e56800011300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274000000002f400,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294506496 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294506496

def c_Sw_m5s3_4294506496 : List ℕ := [0x130108e0570553f207643007c41803c40a03b40803a93300344705e4840ae42207b41a0ad46c02145e02545c02020400273b0ac7780ab62807a61a0aa6120a976001f61004d75202260203975002360004c20708d2030172010161ff0151fd0141fb0132fd04b2fb04a2f90382f70495bd0595a607935608c30300705b0199870344d802a4ca0484c205d4c00114bf0244bd0a84b200b4b000d4af0784ad0774ab01049b0042090017f00009db0e60005eb1b01ad0ab05c09100a1550a71530a654213b00200c00509c15d0090070123f207693300320400220708d2030172010161ff0151fd0141fb0132090019db0e60005eb41641415a15815600809f0a45670a315400a15307556504600041641415c15a15815600509c13a6a70a12a805b2ab0a56a807300400c00909a00304700055840b4094062ac2a62a42a215c15a00609b13915600a15905c1550371530285590360004092a62a42a215c15a00909a00a1530751550a45650465670a300400c0090361570295580981591380030a215d0090070126a907400093241641440b4093f32a715a09813755a13600800c15600a0050731550371530280006a855840b40915c15a15800600209800a15503715302855903600800c00309f1591350050a16a61346931331570a015d0090070120009324094063f32a52a215a09213200400c00903655802815200a15913115713015512f6a412e00309f69312d15d0090070120009324094043f32a315a09112c2aa05b2a912b2a712a2a51292a31280006d02ac09012770c1262fc0082ff05a6fc1252fb1242f91232f71225bd12105801a0570435ad04530300705b01998703400046d45d3001ab05c0720712fc0082fb07270e09b2ff0546fe09a71609c5c71205bf11f05801a0570442f909e2f709d5af05830300705b01998703400047746f45f3001a905c0710982f80082fb07271609c5c711e2fd07170e09b5bf11d2ff0546fe09a05801a0570442f70995af05730300705b01998703400047746f45f3001a705c08f00f1ad0591a90581a70571af0561ab0455bc0555ae0445ac04305601a05d08f05911c2f70921b108e2fb07271611b2ff0542f90986fe11a2fd07170e1196e61181b300e05b01998703400048546d45f45d44643142341b40b3f330108e1171ae00f1ab1161a91151a71141ad1131b300e9870340002fe2fc2fa2f82f61b005d08f1125d411105c0359870340004854313011b108e0082ff0422fd0412fb0402f903f2f70533010351b000f1af0705bd1101ad06f1a906e1a706d5ad10f1ab06c5af10e46d10d45d10c05801a05708d45f10b05d10a6111096011084461076030520b001b35608c3030071b300e05b0199870344c00114b200b4b000d7f00009db0e60005eb20708d0082ff0422fd0412fb0402f903f3010351b000f1af0971ad0961ab0951a90941a70935961062f70926e61053030071b300e98703400044705c05708d09134b08c34d08d34f08e35108f3531043551032061029870343590909db0e600035608c0022030172010161ff0151fd0141fb0135ea01d0b00060ad06b75a1010ab0237511003520913550ff3510ea34f0e934d0e834b0e73570fe2070fd2050039320344bb06a4b000d49b0043590902090010af0057f00009db0e60009870340022030172010161ff0151fd0141fb0135ea01d0b00060ab01f7610fc0ad06974a0fb20500393203420708f4c00114ab01049b0042090010af0057f00009db0e60009873510ea0022030172010161ff0151fd0141fb0135ea01d0b00060ab0237510fa0ad0687420f920500393203420708e4b000d4a301e49b0042090010af0057f00009db0e600098734f0e90022030172010161ff0151fd0141fb0135ea01d0b00060ab0227530f80ad06773e0f720500393203420708d4b200b49f01849b0042090010af0057f00009db0e600098734d0e80022030172010161ff0151fd0141fb0135ea01d0b00060ab0227530f60ad06673c0f520500393203420708c4b200b49d01c49b0042090010af0057f00009db0e600098734b0e70f47ef0f37ed0f24460f13f20650060f005a0ef7f100449a0ee9320349860ed0ae0ec7f30eb7eb0ea7e90e97e70e87e50e77e30e60009db0e6,
0x146c02176001f45e02575202245c02075002375d0b505801a0570600aa0060ad14e60c0b705d03f1b10355eb07635503e35608c3030071b300e05b0199870344ca0484c205d4c00114bd0a84b200b4b000d0af0057f00009db0e60004152050b001f04240304f3f70875fb0275ef0260ac0060ab03615d0090070120b10529330036020cf4b200b4ab01049f0180af0057f00009db0e600055941941440b4092050360b841609c60f0b600400c00308655b04175e0b415904046a0b240304f5fb07e70a0b074a04e2fe00845607d2fd04b2fb04a2f90382f70495a60791ac00f1a708f1af06c1a90711ab07230105e00903605801a05d03f0570605eb0761b108e35503e20701b15d00900701247605f46e08546c02145e0250b105245c02015b05115702993300376a08476208376001f75202260203975002335608c3030071b300e05b0199870344ca0484c205d4c00114bf0244b200b4b000d4ab0107f00009db0e600055941941440b4092050ab0360bf2fe0082fd0be2fb0bd2f90bc2f70bb3030079870340003001af05c06c00f1ad0591a90581a70571af0561ab0455bc0555ae0445ac04346c02145e02545c02076001f75202275002335608c1b300e9870344c00114b200b4b000d7f00009db0e60001b00ab0570600604020423f705e15d00900701293300300055941941440b4093012050ab05905e14d6f614c45704e74b07e5fa04f35608c4ab0107f00009db0e60004033012050ab05906014b44b08873f14a6ea1495ee08735608c49f0187f00009db0e60003f73012050ab05905e14854b14715600a15b0ce15905c1550371530285650460005584143fa15c00505307515200a1550cd5470cc56504600400c00308655b04115904000903615b05115702900055941941440b4094023f615c00604200a1550cb1530ca00055b15c15a1581560410ba5690b900200c0050825520810004194021590080060400701ae00f1ab06c1ad06f1a906e1a706d5bd0605af0c05ad0c146c02145e02545c02076001f7520227500230aa0060ad0c873a05e4460c959703f1b10350b101d35608c1b300e9870344c00114b200b4b000d49b0040af0057f00009db0e60005ea05d03f0971ae00f1ad0961ab0951a90941a70931b300e9870340005971b003f0532f60082f903f2fb0402fd0412ff04230103505d0c95971463f30502040022030332010321ff0311fd0301fb02f44705e60f02e5fb0275f302d5ef0265ed02c73b0c80ac0060ab08e20701b0b101d35608c3030079870344bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e60005ea1b10350c25bd06041803c05c03520400230000846c0212010c71fd0c61fb0c52030c41ff0c32f70532f903f2fb0402fd0412ff04276001f61004d60203960004c35608c3030079870344c00114b200b4b000d2090017f00009db0e60002061b10ab08e03530000805d0602f70532f903f2fb0402fd0412ff0425bc0c21b007646c02141803c76001f61004d0aa0060b11452040020ad03d20708d2030172010161ff0151fd0141fb01335608c3030079870344c001149b0042090010af0057f00009db0e60005eb35407600f1ad06f1a906e1a706d1ab06c1af0705ad0c15af0c05bd06005c07646c02145e02545c02076001f75202275002335608c1b300e9870344c00114b200b4b000d7f00009db0e60005eb1b00ab0760082ff0bf2fd0be2fb0bd2f90bc2f70bb1ae00f1a708f1a90711ab07230108e4840ae41a0ad44705e73b0ac7780ab42207b61a0aa6120a91ad0913f207643007c40a03b47605f46e08546c02145e02545c02020400262807a76a08476208376001f75202260203975002320708d2030172010161ff0151fd0141fb01335608c3030071b300e9870344d802a4ca0484c205d4c00114b200b4b000d49b0042090017f00009db0e60005eb1b00ab05c07600c0030ba0050825690b955208115809f15702955809b00909a2a50922a30914071444051435ff1425fd1412a709874e08045a14074c07f45813f15b13e5aa13d5a813c4170b84150b760f0b660d0b540304f75e0b475c0b35fb07e46a0b24680b174a04e70a0b07080af45607d2fe00805801a2ad02b15d009007012,
0x11ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c2090010af0057f00009db0e60000050140db15a00a15916d1570da1550a71530a65420d915d0099330033f30502040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600000901308e1b006020701b0b100805601135608c9db0e60000ab01206400200c0050e56d00905800080070120090614310632ad02b15d00993300320400220708d2030172010161ff0151fd0141fb0136290625ea01d4d802a49b0042090017f00009db0e60000b100800c0030640050e56d00905800082ad02b15d00900701243106300906193300320400220708d2030172010161ff0151fd0141fb0136290625ea01d0b00114d802a49b0042090017f00009db0e60000560110110aa0060ad0190af0059db0e60000b005601101a05902105d03f1b10355eb03d05b01998703449b0047f00009db0e60000ad05601916c6b816b2a805b2a50a056916a2a316915600a15b0ce2ab0a56b51685650462a70746a807315905c15503715302800400c00916755903600302243007c41803c5800082ad02b15d00900701240a03b40803a41501f9330032040022010c71fd0c61fb0c52030c41ff0c362807a61004d60203960004c20701b35608c4d802a4c00114b200b4b000d2090017f00009db0e60000b00ab05601103655804741803c40a03b40803a61004d60203960004c0aa0060ad02105801a05d03f1b10355eb07635503e0b10626280634300646d00905800082ad02b15d00993300305b0199870344d802a4c00114b200b4b000d0af0057f00009db0e60002050560030220224670d745704e44f0d644b0884490d475b06b74b06974306873f06773d06635608c4bb06a4ab0104a301e49f01849d01c7f00009db0e60001b00ad0590210e415a00a1590e31570e21550e11530e000058015c00800a15b0e41590e31570e21550e11530e058106400200c0051664310636d00900090616290622ad02b15d0090070120b003e93300320400220708d3540762030172010161ff0151fd0141fb0135ea0074d802a2090017f00009db0e60001b01ad0580070082ff0543010df6fe0de45e0257520dd60303b40b04241803c61016576102140804146d0552fd04b2fb04a2f90382f70495bd0593fb0dc41501f2040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c0ac0060ab06005601a20701b05d03f0b101d35608c30300705b0199870344c00114bf0244b200b4ab0104a301e49f01849d01c49b0042090010af0057f00009db0e60005ea1b01ad05800700a15b0db1570da5420d93f30505eb07635503e0b106100800c00505315d00900701200304715905c1550371530289330035590369db0e600041941440b4093fa20504200830108b2ff05a6fc08a45c0207500892fb04a2f90382f704960103a35608c3030079870344b000d7f00009db0e60004082fc2051ad0ad0570410082fd04b2f90382f70491ac00f1a90401a70231af0561ab04530108b2ff05a2fb0d85ac0436fc08a05601a05902245c0204670d745b08045907f45704e44f0d644d0d544b0884490d475008975b06b74f0d374d0d274b0697430687410d173f06773d0660ac0060ab04c60103a40903605d03f1b10355eb07641501f35503e0b10526020cf35608c3030071b300e05b0199870344bb06a4b200b4b000d4af0784ad0774ab0104a301e4a10d049f01849d01c0af0057f00009db0e600055941940b2050361646fb1632fc0082f909e2f709d5aa16230300798703400045a3002fe2fa1a905c0570401612fc0082f91606f915f6ed15e2f70995a815d59c15c30300798703400045844c3002fe2fa1a705c05702315b1ae00f1ad0791ab15a1a71591a91585b71575a707d59f15659915559b1541b300e98703400046645644e44a4481b00590220082fd04b2fb04a2f90381ac00f1a90711ab0723011532ff0af2f71521af1511a71507090b15b914f46e0854690b347605f76a084762083,
0x100f1a70231a904030108b2ff05a2fb0d81af0561ab0456fc08a5ac04345c02075008960103a4090031ad00720400205902120303345b08045907f2010321ff03144d0d51fd0301fb02f05d03f1b103560f02e74f0d374d0d25fb0275f302d7410d15ef0265ed02c5eb03d0ac0060ab01220701b0b100805601135608c1b300e9870344bf0244b000d4af0784ad0774ab0104a301e4a10d049f01849d01c49b0042090010af0057f00009db0e600000000a15517d15317c57217b42207b61a17a76b05f4771791591785c71773010df1aa00f1af1761a90581a70576fe0de5ae04445e0257520dd15b05115702960303b55804740b01500200c00501400901315d0090070659330033f30501ad0072040020590212030332010321ff0311fd0301fb02f1b103560f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100805601135608c1b300e9870344ca0484bf0244b200b4ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600040900305b2a91752a70742ab1742a51732a317215800a1550cb1530ca6a80a26aa17155a08615b05115702955804700200c0050140090132ad02b15d0090070659330033f30502040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600040b40901508115800a1550cd15317015b0511570295580535530825470cc54516f15d00993300341501f40304f3fb0dc3f70873f516e204002203033201032]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294506496 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294506496) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294506496 12 c_Sw_m5s3_4294506496 (by decide +kernel)

theorem lb_m5s3_4294506496 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294506496 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294506496 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294506496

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

def f_2 (x : Fin 5 → Bool) : Bool := (4294443008 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294443008

def f_3 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294506496

def f_1 (x : Fin 6 → Bool) : Bool := (18446743562348396544 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4293970944 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4293970944

def f_6 (x : Fin 5 → Bool) : Bool := (4294626304 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294626304

def f_4 (x : Fin 6 → Bool) : Bool := (18446743562355736576 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938164792069509692100968448 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (23 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104463__k8

theorem PEqualNP.Outside.V_meta_104463__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792069509692100968448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792069509692100968448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104463__k8.upper, PEqualNP.Outside.V_meta_104463__k8.lower_0⟩
