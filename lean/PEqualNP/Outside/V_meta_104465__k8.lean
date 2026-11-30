import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104465__k8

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

def f_m5s3_4293953664 (x : Fin 5 → Bool) : Bool := (4293953664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293953664 : List ℕ := [0x1000000000000000000bfbac0000530000000ce0033f9e000000000000000000000000000001fc0000002040000002940000000014e0000002411f8f4763800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000238000000000000000000000000000000000000000000000000046001880000b9800000000000000000000000064800000000000000000000000000000000000000000000000000000000000000000000000000000055000000000000007e000000000005ac00000000001990000000002914470371b00000009a800000000002b8000000000000000000000000001580000305980000000006f2880000000017abc5d80000009480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c00000000000000000000000000000000000000000000000000000000000000000000000000000000254000006c000000395c80000002e800b48000000000000000000000000000000000000012c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004900001c6000000000002b000000000364000000000c000005a00000000000000000000000000000000598002a2c4f274e27037800000036800000000000000000000ba000000000000000000003d80000006c000000000002be000000000000000000000059800000000000000000045650000000006b80001252c9a07c4f180bc5c00990031084c8a0c0000000000000000000000000000000000000000000000000000000000000000000c28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a0000225a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c800000000000013c0031c000000000000000002c20000000000000000000000000a686410026200000018ac49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba4923912ca4200000032b44c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050cc20000000000000000000000000000000000000000002a6d6005086a0000000017200000016fb75dada0000000000071000000000000000000000000000000000000000000000000000000000000000000000000559314100002e000003200000005f000007300000000000000000f170ee733b00000007ab1800000000000004d00000003a0000000000000000ac80000df51800f80000003280013802a4d5be9a96eb112818201207010280d,
0x10000000000000000000000000000000000000000000000000000000000000000000000b4000011400000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f3b0000000000021c00000000000000064ec0000000000000000000000000000c300001112b960010032003080000004e80000000000000003cc000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000008b8100000000046a360000000000049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114000000000000000000000000000000000000000000000000000000000000000000000002a80000110000000000d800000000000005d400000000000000000000000000000000051f0f6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015700001ec00a2802f54b00000000055d1ae20000000000000001df6c00000000000003360000000001c4f802aada6db9cd600000000000001ba6e0000000000000001e15b0000000000000000750000000000000000000056800000000000f40000000002f0000000cd0004c0050800009981ae8000000000d200000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000000a54321200000000000000000000000000000000000000000000000678000000000000000000000000000022a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080000000021e000000054000000000000000000005200000000044000008400000000000000000000000009f074007d1d8ea1d0b83800693fa0000000086c280000790000000000000000000032e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660000000005219a00000000000000000000000000000000000000a4bb552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006580000004a8000000000000000000000000003b000a8000000000ce8000000d080000006525ca872984be5c00,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbde00000000000000000000000000000000000000000000000000000000000003a1d200000000000000000000000000000000000000000000000000000000000027a00000000000000000186006431b8b0000000000000000000000000000000250dd000000055268f0000000000013499a14ceb6000000000000022e000000000000000000003246232af572b5580000000000000000000000000000000000000000000000000000000000000005033195208f4700182c05faf800d469b48018cc563b12000000000000000140dca8d429f79a7536987a3c9e172b82544e25140100000fe1cac01e0300001fa240884c00008001c180b000020201000840000000000000000000000000000000000000000005f8000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000100000000000070000000000000000000000009100000000088800000000000000000000000000000000000000000000000000000000001a0000000000c00000000008c000000000000000001f80500001f6fa1000000000016c0000000009600003e6ba0000000016200001f01900001ee09824160d26000000000000005200000000000000000000000000000000000000000000000000000000000000000000000000000030200000000000000000000000000000000000000000000000000000000000008200000000000000000000000000000000000000000000000000000000000024e00005ec0000000b42e0000000000070800000000000000000000000000000000000002cece000000000000022c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d400000009c480000000002c15d26000000000000018cbf9200000000000000000000000000a00001380000000622b0000000001ecd928000000000000000136f100000000000000004ccb0000000000000000af000000000590000000000000000002c600000003e000000000167f8011a5a00000003f000000000968000000000000000000000000000000000000000000000000000000000000000000000000000000000000184000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293953664 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293953664

def c_Sw_m5s3_4293953664 : List ℕ := [0x10446ba04345303345b02948402742204246e03241a01a45c04145401c74709374f09277802861a04076202c61201675004d7480300aa0030ad0565fe0554061454081445f606c3fe06d43009100400c0030af2a50b82a30b758014357314256b14155814054e0c50b10092ad00600700a5f80149330015560c700901b3560ab1b301005b0129870384d80204ca03f4c20074bd0904b00194af0174a80044a701f0af0027f00009db0f60005514012051550af0242ff0652fd0642fb08f2f908e2f708d1b00b130302398703800093246f45d45a4554523002ab1550050b100f1ff0701fd06f1fb06e2070ac20505420304c20103b5f90095ea0150b00030ad08c73a08b44608a5970b135513f74713e35303a35103974813d0ab02877902748503e05c0130570890590865d40825bf0885aa0c61a80ba1a713c3fe06d54e0c53560ab05b0129870384d80204a800449b00820900e0af0027f00009db0f600093246f45d45a4554523002ab1b01550050b10111ab0811af0c41ad0c35a50c25a20c105c0ba1b301098703800046f45d45a4554523001b01a81a60ba0876f50530580132fe0240570312fd0c02fb0bf2f90be2f70bd5a50521ae0111ad0b91ab0b03030231b301005b01298703800045d45a4554523001b01a81a605c0ba13b5ab0860580130570315a508505b01298703800045a4551ad05c0b913a0560130591395ad1385a213705b01298703800045d4521ab05c0b01363ff06c5f713569e1340ac0030ab0162a60050b100961301a2ab0512a90505f801441b06b6a006a4c20074a80044a701f0af0027f00009db0f600056a54f4012ac2a42a22050030af0b900400c0030680006925423f300800602f0bc2aa0052a90bb2a70ba0006932ac2a42a202e0052ab0bc2a90bb2a70ba6920b900400c0030682a50b82a30b754306915400d1530265450af2ad00615d00b00700a3f206793300120400f1ff02f1fd02e1fb02d2070ac20303d20104e20900e9db0f60005eb3f63f415a15815600802d00d1550691530b654206800200c15d00b00700a3f206793300120400f2070ac20303d20104e1ff02f1fd02e1fb02d00502520900e9db0f60005eb5453f415a1581560080af1331ae0111ad1321ab0841a90661a70b51b30109870380002fe2fc2fa2f82f61b005d0ae1315d503e05c04f9870380004854313011b10ad02430104f2ff0652fd0641b00111a71302fb12f2f912e2f712d1ad0831a90825d512c1ab0815a512b6f512a1af0b45bf0b346f1294851280580130570ac05d1276131266291254461244550b25f90090b00633560ab3030231b301005b0129870384d80204c20074a80047f00009db0f60005eb2070ac1231ae0111ad1221ab1211a71201b104f3000242ff11f2fd11e2fb11d2f911c2f711b1a90b159611a6e61193030231b301098703800044705c0570ac0b034b0ab34d0ac34f0ad3510ae3531183551172061169870383590af9db0f60003560ab00f20303d1ff02f1fd02e1fb02d20103b5ea0150b00030ad11575a1140ab03074903a3520b03551133510fa34f0f934d0f834b0f73571122071112050019320384bb1104a800449b0083590af20900e0af0027f00009db0f600098703800f20303d20104e1ff02f1fd02e1fb02d5ea0150b00030ad06274c10f2050010ab0309320382070ae7490394ad0224a800449b00820900e0af0027f00009db0f60009873510fa00f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab04d75110e35303a35103974810d0ad03c74610c2050019320382070ad4b00194a701f49b00820900e0af0027f00009db0f600098734f0f900f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab02c76310b35303a35103974810a0ad03c7461092050019320382070ac4c20074a701f49b00820900e0af0027f00009db0f600098734d0f800f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab02c7631080ad06274c10735303a3510397481062050019320382070ab4c20074ad02249b00820900e0af0027f00009db0f600098734b0f71057ed1047ef1033f210244610100610005a0ff7f100849a0fe9320389860fd0ae0fc7f30fb7eb0fa7e90f97e70f87e50f77e30f60009db0f6,
0x11ff0e220309d20109c6120166000475f802a0aa0030ad03020502f4141696b40c82070630b10155eb02d3f50a06950dd3f705d5640e154707b3560ab4c20074b00194a800449b00820900e0af0027f00009db0f60002ab15a15815615300800303d16820200f1fd0d82011671ff0d71fb0d66110e05ff0565fd05e5f304b5ed01e4c10df4af0174ad0224a304a49d01820900e7f00009db0f60002062040ad0301660ac0030ab0b760c0954bd0900af0027f00009db0f60004152050b000302f0052a70372a50362a30356a10b155101d15a00d1550695420681590de1570a215307b54605d3f61652ab0dd2a90a16940a03f41643f20675ee1635ec16200200c0090dc5ea0150b00030ad09b00502e5f902b40104e2ad00615d00b00700a93300120403d0ab0304a800449f16149d01849b0080af0027f00009db0f600074802e0052ab09f2a90db15a00d1590d454202f69302e3f20675ea0150b000300909e1570761550721530752a70372a50362a30350ad09b2ad00615d00b00700a5510da6a10d95f902b93300140104e20403d0ab0304a800449b0080af0027f00009db0f600074800502e00d15707315302654b0745450253fb07a3f502100400c5f304b5ed01e0030500ac00300901b15b01d15905b0b100915d00b00700a5500b41550895f801493300120403d0ab0304a80044a304a49d0180af0027f00009db0f600074840104e00f1fd0d820309d20109c1ff0d71fb0d65ff0565f809b5f304b5ed01e0ac0032070630b103d0ab0303560ab4af0174a80044a304a49d01820900e0af0027f00009db0f600074820403d0ac20600f20303d20104e1ff0701fd06f1fb06e5f90095ea0154a800449b00820900e7f00009db0f60007482040b103d0521ae0111a71601a90c65a40875a915f5ab0861ab0b01ad0b905801305d0ae1b301005b0129870380006f445d45a4584554522fe2fc2fa2f82f61b00560510052a70792a307715600d1530bb2a50b83f915e2ab0512a90505f115d6a006a3fd05c5f509a0ac00315905b0b10092ad00615d00b5500b41550895f80140ab0b79330014a80044a505a4a115c0af0027f00009db0f600040120515a00800305015b69d15a2a60052ad0062a304954c0990009323fc2aa2a82a41530080030bb15954815869815715200d15d00b1570780009323f82a515a1581540030b80052a70792a50782a307715600d00901b15b01d1590d51530345500b12ab0512a905056a06b1550896a006a2ad00615d00b41a01a40002b9330016120165f802a4c20074a80047f00009db0f60002050ab0030b71565581554080486000470aa0030ad0595ea0583f20985430d415800d15b0b300800c0051540b100900306a15d00b00700a5f80146a10b11570761530754b00194a800449b0080af0027f00009db0f60009325504012051540b415356a15241a01a6120160aa0030ad0595ea0583f20985431514c200749b0080af0027f00009db0f600020515b0b00090b31502a60052a514f2a314e15a00d1590b12ad00615d00b1570761530752ab0512a90500009326a15501540b114d2a60052a514c2a314b2ad0062ab0512a90500009326a11590b114a00200c00507455909754a0730004093fa1570080060af0af5500720004012051550890130590b30570315be0b45a50521ae0111ad0891ab0b034f14905d0817630323560ab1b301005b01298703800046e45d4554521b01a81a608101420400f4000961ff0701fd06f1fb06e2070ac20303d20104e3000245f90095ea0152ff0532fd0710b00036f40870ad0570580130ab02c74e02905703176303245a0b92fb0d32f90d22f70d15a50853560ab30302305b0129870384c20074af0174a800449b00820900e0af0027f00009db0f600046e45545234e1ad05c0890811aa0111af0c41ad0c35a50c25a20c11b301098703800045d4554521b01a81a605d0810881a80111a70d05be0891af0525a40311b301098703800046f4551b01ac1aa0570880111af0521a90881a70d05a40315be0890560130590cf7081481ad0b91ab0b005d0ae2f91474690ce75d0cd60c0954141462f70cc2fb0942ff0532fd0711b10ad70e0cb6fc0ca6f40c93000b16b40c82aa0052a70462a90456c2,
0x10f26f017e2aa0052a70462a90452a50616c20446ba0434510f148402742204246e03241a01a4080487450f077802861a04076202c6120166000470aa0030ad01e5f405c5ec0213fc0ef3f40252a304957306056b03454c09954402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e45401c74802e3560ab05b0129870384d80204d017d4ca03f4c20074b00194a80044a505a49d0180af0027f00009db0f600030115300f0583f20985eb05954302d0ac0030ab02a15905b55009e15b0b30b10dc5f902b00800f15d00b93300120400e4a800449b0080af0027f00009db0f600040000801500400c00300f00700a93300120400e00040000800f17c15600d1550691530b615d00b93300120400e00054315a15802d09f15a00d15917b2aa0052a907d6a70aa4070555ff0565550ee40505f5fd05e0ac0030b10541570761550721530752a70372a50362a303535507c00909e5510da6a10d90ab02a5f902b2ad00615d00b93300120400e74802e4af0174ad0224a80040af0027f00009db0f60004000050150db2a80052ab09f15a0152a70372a50362a30356a102d15902f15500f2ad00693300120400e00040000800300f08a05c04f5970ed1b00512ff0a87090ec2fd0a76f90eb05707f6f50962fb0a56f10ea2f90802f70a66eb07e6e90a430003945c0417500e946e03276217a44708b60104840917961301a41b06b3f705d45b02974f0574590a374d06245303374703c3fd05c5f509a73b08c41502f6a90a92aa0052a917856b0d55470de40505f3f50213f30585fd05e5ed01e5eb0590ac0030b10540ab02a2a70372a50362a303535507c5f902b6a102d15500f2ad00693300120400e45401c74802e3560ab9870384c20074b00194af0174ad0224a80044a701f4a505a49d01849b0080af0027f00009db0f600040015900800302f1771a60ba1a917645b02945303374f05774703c1b103093300120400e45401c74802e3560ab4af0174a701f7f00009db0f600046f45d3001590ad0390652fe0242fd0642fb08f2f908e2f708d3030239870380003001b103008a05c04f5970ed1b00512ff0a82fd0a72f90802f70a605707f2fb0a57090ec6f90eb6eb07e6e90a46f50966f10ea30003045c0417500e96010484090af3f705d5470a215601545b0294590a340505f4530333fd05c3fb07a3f502144708b3f305874f05774d0625fd05e74703c5f509a5f304b5ed01e73b08c5eb05941502f0ac0030b10540ab02a2a70372a50362a303535507c5f902b6a102d15500f00700a93300120400e45401c74802e3560ab9870384b00194af0174ad0224a80044a701f4a505a4a304a49d01849b0080af0027f00009db0f600040015a1580080030150242ff0652fd0642fb08f2f908e2f708d1b003093300120400e30302398703800045d3001570ad03003045b02945303374f05774703c1a70e81a90e793300120400e3560ab4af0174a701f7f00009db0f600045d3001b01570ad03008146f0ba45401c74802e3560ab00045d45a4523001b01a81a603001515200d2ad00615d00b93300120400e0002a62a42a215a1581561540080030150b15510e693300120400e0006a140015400302d02d5661755560c72a70372a50362a30356a10e655007220400e00040015500800300f00f2070b21ff0701fd06f1fb06e20304c20103b5f90090b003045401c35303a35103974802e3560ab4a800420900e7f00009db0f600020400e1744191736b81725681716110e02aa0052a907d6a717015400d15b16f15916e15716d15316c4070555ff0560ac0030b10540ab02a2ad00615d00b35507c5f902b93300174802e4c10df4af0174a80040af0027f00009db0f60005675574002a62a42a220500302d0030ad05e0ab0165fc05f61301a2040300b101540416b5eb02d6a416a3f50a06950a12a80052ab03d41b06b3f705d56b0345540e554707b4c20074ad02249b0080af0027f00009db0f60002ac2a62a42a215a1581561530080030150e41fc00f1fb0e31ff0e220309d20109c6120166000475f802a0aa0030ad0302070633560ab4c20074b00194a800420900e0af0027f00009db0f60002040b003000f1fd0e41fb0e3,
0x10881ad0b91ab0b005601305d0ae2fb1a005919f2ff19e2fd19d2f90802f70a66f619c1b10ad6ee19b6eb07e6e90a430001045b02974f0925fe0554060aa40219a3f70f33f51996a607d6a21986971976950a12a80052ab0a96a80f545303344f19648402746e03245c04140804874709374319577802876202c75004d6000470aa0030ad04b5f606c5f207a4300913fe06d3fa0742a70792a50782a307758019455909754e0f454a0735470a254519315600d15300f00400c00305000901b15b01d15905b5500b40b10091550895f80144000082ad00615d00b00700a93300120400e45401c74802e3560ab05b0129870384d80204c20074b00194af0174a80044a701f4a304a0af0027f00009db0f60000000101b10300003000100ba1a70e81a90e745b02974f0925fe0554060aa6a607d2a80052ab0a96a80f545303346e03245c04140804874709376202c75004d6000470aa0030ad04b5f606c5f207a3fe06d3fa0742a70792a50782a307755909754e0f454a07315600d15300f00400c00305000901b15b01d15905b5500b40b10091550895f80144000082ad00615d00b00700a93300120400e45401c74802e3560ab4c20074b00194af0174a80044a701f4a304a0af0027f00009db0f60003001b00100111ad0831ab0841a90661a70b55d503e05c0130591924590a305707f74d1914840277780280aa0030ad01e1af0c06f80a76f50715fc05f5ec0212fc0154040ee3f40252f702a1b103030100f2f90232fb0165540e554402600400c00305000901b15b01d5500b40b10091550895f801440000800700a93300120400e45401c74802e3560ab1b301005b0129870384d80204ad0224a800449d0180af0027f00009db0f600015300f1901aa0111a90665d503e05c0130590f21a718f4510f12aa0052a70462a90452a50617450f06c20446ba0435f405c42204241a01a3fc0ef05718e61a0406120162a304957306056b03454c0991af0bf1ad0d36fd0946f00a548402745c04177802875004d0aa0030ad01e5ec0211b10303f402530100f2f902354402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e3560ab1b301005b0129870384d80204ca03f4c20074b00194a80044a505a49d0180af0027f00009db0f60002fb15301618d05d03e5d40821a80111a718c1af0be1ad0d21ab18b2aa0052a70462a90452a50616c20446ba04348402742204241a01a77802861a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e3560ab1b30109870384d80204ca03f4c20074a800449d0180af0027f00009db0f60002f91530230152fe02430100f2f702a3030239870380002fc2fa2f815301518a1a60111af0bd1ad0d11ab1891a91882aa0052a70462a90452a50616c20446ba04342204241a01a61a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e1b30109870384ca03f4c20074a800449d0180af0027f00009db0f60002f715302a1871ae0111ad0831ab0841a90665d503e05c0130590cf4690ce75d0cd60c0954141861a71855640e17080a805707f6f50532aa0052a70462a90452a50616c20446ba04348402742204241a01a77802861a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e45401c74802e3560ab1b301005b0129870384d80204ca03f4c20074bd0904a800449d0180af0027f00009db0f60002ff2fc2fa2f81530151841aa0881ad0855cc1835a403147c18205601305d0ae2f70cc2f90806eb07e3f70f36971817701801b10ad43009158017f54707b70e0cb2fb0946fc0ca2ff0532fd0716f40c9059]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293953664 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293953664) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293953664 12 c_Sw_m5s3_4293953664 (by decide +kernel)

theorem lb_m5s3_4293953664 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293953664 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293953664 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293953664

def f_m5s3_4294477952 (x : Fin 5 → Bool) : Bool := (4294477952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294477952 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000009e0000000000000000a280000000000000009000000004ea71360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000001d200000000000660000000000000000000000000000000000000000000ba8000000000019600000000000000000000a1000000000000015400000000000564000000000016d00000000069344f6e06f8000000000000000000000000000000000ba00000000000000ac000000000005c000003d2b400000000000000000000000000000b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000c05e008a800005200000000000000000075800d600000000000000011a00000000000000000000000000000000000000000000000000000000000000000680000000000000000000011c000000000000000000000000000000000000008a0000089000005c00000000000b4800000000000000000002d000000000000000000000b6000006a000000000898006a28168b1c6e270800000000000000000000000000000000000000000000000000066800000034800000000000fe00000000000000000000280000000001a0000000000524e00000000033800010f42ae03a1c138984a008c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d8ea0063000e6005f8000000000000000000000000000028e0000000000000002c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007252000000000000000000000000000000000000000000000000016200000000000000964a389c0de00000000000000000000000000000000000000000000000b00000000000000000002c0000000000000000184000000000000000000b600004bd44a15027d3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f4c0009d8027c00000000000005440000000000000ab0000000000000000000000000000000000a1de40000004d80000bd0000000000000000004e99200000000000005400000000000000aa80000000000000001d9188e341180000000000000000000000000000000009880000000000000003b8000000002f000006cd2c000053800017c7439dcc99108640c1404010220e,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000b466000024a008c00000c30000000000000000000000000000052a900000000000000000015e0000000000000000000000000000000000000000000000000000000035c00000000000000000000000000000c4000024c008b800012300000000000000000000000000000000000000000000000000015f0000000c5000025a008b001d83f00000000000000000000000000000000000000000000000000015d0000000000000000005c80000000000000009e990000000000000000518bc000000000c87c8024400004361c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008139000027e00000000000000000000b5802a600000000000004d0015800000000000000000000000000000000000000000000000000000000512ee00000000000004ce65780000000000000000000000001380000280000000000ca00000000000002a40000000000000000015700000000000002dc000000000396f0000000721e5153700000000000000000000000000000000000000000000000002ed3000000000000000000054aac0000000000000b92f8000000001b400a680150003c00000e57d0000000000000000002dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d00000000000405fe00000ac000000000000000000000000000000000000000069800000000000000000002b6000000212000000000000000000000000000000000000000000000000000000006c0000000000000000000000000000000000000000000000e8000000002060000000000000000000000000000000000000000000000000002b80000000010500000000000088000084410000000000000000000000000000000000000000000000000000002b4000000000008100000005d0000000000000000000009e00000000000004000000260029c000000000007f000c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127000000000000000000000000000a480000000000000000000000000000000000000000000000000000000000000000000006a800000000000000000000000000000000000002500000000000000000000000000000000000000000000000000000000000000000090bb4e8a3000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd2400000000000000000000000000000000000000000000000000000000000016a3e97000000000000000000000000000000000000000000000000000000000000018d4c00000000000000000000000000000000000000000000000000000000000014a0000000000000000000000000000000000000000000000000000000000002254f00000012e00000000000000011b8e47e3d1d0000000000000214000000000000000000000b42e1894492411e3600000000000000000000000000000000000000000000000000000000000003e24920b2582ba11068240a02592b954a584c160000000000000000000000da5636154a94c6eb71b68843a1ae37b5541e0c980600000f51e2580a0300001e8200984000007b8601612004d5f001002bc0000000000000000000000000000000000000000000000000000000000000000000000000000000015c00000000000000000000000000000000000000000000000000001e0000000000000054000000000840000000008c0000000004b800000000000000000338000000000008b00000000000000000000000000d000000000b200000000058c0000000006e0000001e60200001e4f1000000000000000000000006400003c0f80000000001e00001de0700001dc097dbf1fa000000000000000166b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016200000000000000000000000000000000000000000000000000000000000000000000000000000f42f1100000000000000545100000000000114000000000000000002ced40000000000000134000000000000000000000000000000000000000033c000000000000000002e6d600000000000000000000000011000000000000000662400000000000598000000000000000002ca00000000000000012a5300000000a00001d400000003e1a000000000000000000000000000000000000000000000000012644000000000000000000b7aec00000000000004890cca00000009a00001b8625f00000001b7b0018e415a000011a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294477952 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294477952

def c_Sw_m5s3_4294477952 : List ℕ := [0x12fb0812f90802f707f1ae0131a70931ad09a1ab0983010914840b64300b54220b444706173b0b37780b26280b161a0b01a90953f20b741a03740002746e05c46c02a45c03945402120400576203c61201676002975003274801e5f801920708f20301c20101b1ff0261fd0251fb02435608e30301f1b301298703b4d80ae4ca0ad4c200e4c00144b000c4a800149b0082090047f00009db0ed0005eb1b00ab05c09112c6f50732fe0202fd12b2fb12a2f91292f712805801005703e5a504930301f05b00f98703b0004553001ad05c09a1272fe0202fd1266fc12570c1245ad0a30580100570c22fb0c12f90c02f70bf5bd0be30301f05b00f98703b00046d45d3001ab05c09800d00303f0050bd56b0bc5460bb1540071530980090385500953f704f3f907e5ef0645f10ba73e04e7400b944a06344c0b815b07d15907c15706205801015d00a0070113010910570593f20b741a03740002793300b4470614840b64300b54220b446e05c45c03945402120400573b0b37780b26280b161a0b076203c61201675003274801e5f801920708f20301c20101b1ff0261fd0251fb0245bf07559c0af59a06035608e05b00f98703b4d80ae4ca0ad4c200e4b000c4a80014a107b49f01d49b0082090047f00009db0ed0005eb1b01a90ab05c0950182a707a2ab0792a90ac6a10786940774010343f404d5f90095ec04c0b00030ab0166130372a50ab41b03f6990aa00200d2a30a92ad01700701193300b2040050050a820708f0ad04020301c20101b1ff0261fd0251fb02456b05f5500225480764c200e4a800149d00649b0082090040af0027f00009db0ed0005eb3f815300809800715503315302200055015c15a15815609500d00303f0090380050a756b05f5500225440a615200715b1233f50285ed05e73c04b44805d05801005705946e05c41a0374000271570a51550a415905b15d00a00701176203c6120165f801993300b5bf07459805a35608e05b00f98703b4c200e4a800149d0067f00009db0ed0003f33002051b01a70ab05c0931225ad0a31aa0131a90751a70741af04a1ad0495be0595a403e05601005d0930591212fb09c2f909b2f709a1b10912ff0732fd0a26f41206e611f1b301205b00f98703b00048546f45d45544643142341b4013f330109111e1aa0131a911d1a711c1ad11b1af11a1b301298703b0002fe2fc2fa2f82f61b005d0931195d411805c03d98703b0004854313011b10910202ff0482fd0472fb0582f90572f705630103d1b00131af0725bd1171ad0715ad1161ab0701a906f1a706e5a511546d11445d11305801005708f45511205d11161111060110f44610e5f90090b001535608e30301f1b301205b00f98703b4c00144b000c4a80017f00009db0ed0005eb20708f0202ff0482fd04730103d1b00131af0a11ad0a01ab09f1a909e1a709d59610d2fb09c2f909b2f709a6e610c30301f1b301298703b00044705c05708f09834b08e34d08f34f09135109335310b35510a20610998703b3590959db0ed00035608e00520301c20101b1ff0261fd0251fb0245ea01a0b00030ad09975a1080ab01e7491073520983510f134f0f034d0ef34b0ee35710620710535509720500b93203b4bb0964a800149b0083590952090040af0027f00009db0ed00098703b00520301c20101b1ff0261fd0251fb0245ea01a0b00030ad09474a1040ab01e74910320500b93203b2070934ab0364a800149b0082090040af0027f00009db0ed0009873510f100520301c20101b1ff0261fd0251fb0245ea01a0b00030ab0327511020ad09274210120500b93203b2070914b000c4a303149b0082090040af0027f00009db0ed00098734f0f000520301c20101b1ff0261fd0251fb0245ea01a0b00030ab03c7631000ad09073e0ff20500b93203b20708f4c200e49f01d49b0082090040af0027f00009db0ed00098734d0ef00520301c20101b1ff0261fd0251fb0245ea01a0b00030ab03c7630fe0ad06d73c0fd20500b93203b20708e4c200e49d00649b0082090040af0027f00009db0ed00098734b0ee0fc7ed0fb7ef0fa3f20f94460f80060f705a0f67f100849a0f593203b9860f40ae0f37f30f27eb0f17e90f07e70ef7e50ee7e30ed0009db0ed,
0x175c0d24681475510483f50563000202ff0832fd0822fb0812f90802f707f5b814605801005d03d5eb02415d00a00701141a03735503540808841805193300b40002720400505703e2070151fd02f1fb02e1ff02d4540210b100920302c20102b61201661005060002374801e5f80195a504a35608e30301f05b00f98703b4c200e4c00144bd08b4b508a4b000c4a80012090047f00009db0ed0001af0ab0581456e814405801044904b05d03d73d05e5eb02405703c5ec0283550351b10252040052070151fd02f1fb02e1ff02d0b100920302c20102b6120166000235f801935608e05b00f98703b4c200e4b000c4a800149d0062090047f00009db0ed0003f53010ab0560202ff0832fd0822fb0812f90802f707f1ae0131a70591ab0981ad09a3010581530481a906059b06344b04e05801046c02a45c03945402173f06405703c76002975003274801e0aa0030ad0425ee04f3f605605d03d1b10265eb0243550350070110b104c93300b5ed04d00903835608e30301f1b301205b00f98703b4c00144b000c4a800149f01d49d0060af0027f00009db0ed00055141b4013f42050480a51560071550a415d00a15b03a15905b0009325513001b01a71520590751a80131a70745be05946e05c1ab0be76203c5bc0c21af04a1ad0495a403e46c02a45402176002974801e35608e1b301298703b4c200e4c00144a80017f00009db0ed0001b00ab05703c0182ab0d12a90d06a008900200d00514355e14240f0cf6070ce0ac0030ab0236010884090562a70872a50862a30851560071550471530482ad01715d00a0070110b104c00903815b03a15904593300b5ed04d4b70cd4b000c49d0060af0027f00009db0ed00055141b4013f63f42050561412aa0182a91406a813f6b813e00400d0030c956913d5590c84180516100500aa0030ad0435f20cc3fa0562a70872a50862a30851560071530481550472ad01715d00a0070110b100993300b5f803400903815b03a1590454c00144a80014a30310af0027f00009db0ed00055141b4094013f63f420505613c6ea13b44b04e73f0645ee04f35608e49f01d7f00009db0ed0003f73012050ab05905813a15a00715913956913855913700800d00505700313615704615503315302200055041941440c40940115c0060570182a90552a50542a305315a0071591352ad0179331342ab0cb6b51332a70ca6ad13255d13115704615503315302200055041440c15c00505713054b12f00400d0030c95590c815600715504715304800903815b03a15904500055141b4094013fa3f63f415c0060560a75440a600400d00303f56b05f00041b3f41530080060480bd00400d00303f56b0bc5460bb00041b3f61550080060470721ae0131ad0711ab0701a906f1a706e5bd0655ad0c35a50c446c02a45c03945402176002975003274801e0aa0030ad0c673a0614460c759703d1b10260b101a35608e1b301298703b4c00144b000c4a800149b0080af0027f00009db0ed0005ea05d03d0a11ae0131ad0a01ab09f1a909e1a709d1b301298703b0005971b003d0562f60202f90572fb0582fd0472ff04830103d05d0c759712e3f308420400520306a2010691ff0681fd0671fb06644706160f0445fb0525f30435ef0425ed03073b0c60ac0030ab0252070150b101a35608e30301f98703b4bf0414ab0364a303149f01d49d00649b0082090040af0027f00009db0ed0005ea1b10260c55bd06541805105c03d2040053000201fd02f1fb02e46c02a1ff02d20302c20102b2f70562f90572fb0582fd0472ff0486120167600296100506000235f801935608e30301f98703b4c200e4c00144b000c4a80012090047f00009db0ed0002061b10ab02503d30002005d0652f70562f90572fb0582fd0472ff0485bc0c51b009146c02a4180517600296100500aa0030b112d2040051ff0261fd0251fb0240ad04020708f20301c20101b35608e30301f98703b4c001449b0082090040af0027f00009db0ed0005eb3540240131ab0701a906f1a706e1ad0711af0725a50c45ad0c35bd06505c09146c02a45c03945402176002975003274801e35608e1b301298703b4c00144b000c4a80017f00009db0ed0005eb1b00ab0910202ff0832fd082,
0x115f1a90601a705a5a715e5b715d59f15c59b06359905d45715b46715a44f15944b04e44904b74b09475b09974309273f09073d06d1b10265eb04035608e1b301298703b4bb0964ab0364a303149f01d49d00649b0087f00009db0ed0000ad0590230cb2aa0182a91586b51576a51565641555541542ad01793300b0004144042a62a42a215300301e1532a80182ab0e86b71526a715156615055614f2ad01793300b0004164062a62a42a21550030190071570e71550e61530e515b03a1590455420e415d00a93300b0005513f43f200901614e00800d0050e35500140030160b00030ad0305ec02820401900701193300b0ab00c49d0060af0027f00009db0ed0004003f501400520306a2010691ff0681fd0671fb06660f0445fb0525f30435ef0425ed0300ac0032070150b101a5eb02435514d73d0190ab00c35608e4bf0414ab0364a303149f01d49d00649b0082090040af0027f00009db0ed0003f52040190051ff0e21fd0e11fb0e020708f20301c20101b5f90095ea01a0b00030ad06d0ab00c4a800149d00649b0082090040af0027f00009db0ed00073d2040190792aa0182a90ac6940772a707a2a50df2a30de6a10785500142ad01793300b0004003f50030160182ab06c2a90552a706b2a50542a305315a0071590140090dd1570461550331530222ad01715d00a93300b0005504003f501414c00400d0030776950792aa0182a914b54514a2a70dc2a50db2a30da2ad01700701193300b0003f515900801400520306a2010691ff0681fd0671fb06660f0445fb0525f30435ef0425ed0300ac0032070150b101a5eb02435509720500b0ab00c35608e4bf0414ab0364a303149f01d49d00649b0082090040af0027f00009db0ed00093300b07c15800715b07d15d00a1550331530221570620009325503001b01a900e00715907c15b07d15d00a93300b2040051fd02f1fb02e1ff02d20302c20102b1a80143010501b102515704615503315302255101e6120166000232070150b10095f801935608e4c200e4b000c4a80012090047f00009db0ed0000ab00c03f00200d0050a856b05f3f907e5f10ba5480761520071550477400b91570623010563f704f5ef06444c0b83f404800903873e04e44a06305801005d03d5eb02435503559c0af41a03705703c15d00a00701193300b4000271b102520400520701559a0601fd02f1fb02e1ff02d0b100920302c20102b1a80146120166000235f801915b03a15904535608e05b00f98703b4c200e4b000c4a80014a107b49f01d2090047f00009db0ed0005510ab01e0981aa0131ad09a1a705a59905d44904b73d05e46c02a45c0391af0583010565ec0283f404855005176002975003245402174801e05801005d03d5eb02405703c41a0373550354000271b10252040052070151fd02f1fb02e1ff02d0b100920302c20102b6120166000235f801935608e1b301205b00f98703b4c200e4c00144b000c4a800149d0062090047f00009db0ed0001a80ab0140d900806c3f50282aa0185ed05e2a90552a706b2a50542a30535450d873c04b15a00744805d15905b59805a1a60131ab0981ad09a05801005d03d5eb0242ad01715d00a05703c35503593300b1b10252040052070151fd02f1fb02e46c02a45c0391ff02d4540210b100920302c20102b1af05861201676002975003260002374801e5f801930105015704615503315302235608e1b301205b00f98703b4c200e4c00144b000c4a800149d0062090047f00009db0ed0005501a80ab0510d246814975d0d370814860c08c41405740808841805161005040d05c05801005d03d5eb02415d00a00701105703c35503593300b4000271b10252040052070151fd02f1fb02e1ff02d0b100920302c20102b6120166000235f801935608e05b00f98703b4c200e4c00144bd08b4b000c4a80012090047f00009db0ed0005503010ab0500d74600d67550d57000d405801005d03d5eb02405703c60408d3550351b10252040052070151fd02f1fb02e1ff02d0b100920302c20102b6120166000235f801935608e05b00f98703b4c200e4b508a4b000c4a80012090047f00009db0ed00040d3010ab05c0d74600d67550d57000d460408d40c05741508c60d0d3,
0x100715917b1570e71550e61530e55420e400800515b00f3f50283f30845ed0305eb0400ac0030b10095f803440000e20400415d00a93300b0ab00c4a800149d00649b0080af0027f00009db0ed0000000182a700d2a50122a90102ab0052a30112ad01793300b0000080050da15800715708515517a1530a915b00f3f50285ed0300ac0030b10095f803440000e20400415d00a93300b0ab00c4a800149d0060af0027f00009db0ed0002a300801117915200715517855d17755f17600200d0051751590dc1570876ae1746ac0ca69a17315b00f40f0cf40d08d3fb0cc3f50286070ce6051725f30435ed0300ac0030b10095f803440000e20400415d00a00701193300b0ab00c4b70cd4b508a4a80014a303149d0060af0027f00009db0ed0002a700800d0aa54807600200d0051711520071590db1570861551706980ab69616f15b00f3f907e3f704f3f50285f116e5ef0425ed0300ac0030b10095f803440000e20400415d00a00701193300b0ab00c4a80014a107b49f01d49d0060af0027f00009db0ed0002a500801216d00400d0030896a216c6a10d040316b5fb0520ac0030b10095f803440000e20400400701193300b0ab00c4ab0364a80010af0027f00009db0ed0002a900801016a6b60e800400d0030896a10d14170ea60f0440ac0030b10095f803440000e20400400701193300b0ab00c4bf0414a80010af0027f00009db0ed0002ab00800500520708f20301c20101b1ff0e21fd0e11fb0e05ea01a5f90090b00104a800149b0082090047f00009db0ed00020400406a2020052010691ff0681fd0671fb06620701560f0445fb0525f30435ef0425ed0300ac0030ab00c35608e4bf0414ab0364a303149f01d49d0062090040af0027f00009db0ed0002040b001006c0090d92aa0182a90552a706b2a50542a30535450d82ad01793300b0003f415b00f0182ab06c2a90552a706b2a50542a305315a0071590121a900e3010ec1af04a1ad0496f40eb5a403e45402105601005d03d1b10267480e90590235eb0400ac0030b104c0090dd1570461550331530225ed04d5510163f50145f90272ad01715d00a93300b0ab00c35608e05b00f98703b4a800149d00649b0080af0027f00009db0ed00040020500e0131a705b1ab16993300b1b301298703b0003001b01ae1ac1a81590120202fb0c12f90c02f70bf1aa0131a90621a705915600715501915301e41508c4071684051672a707a2a50df2a30de2ff0732fd0a260d1665ff1655fd1646a107800200d0050e300901615b03a1590453010ec1af04a1ad0496f40eb5a403e4540214170ea0560103f308405d03d1b10267480e960f0440590235eb0400ac0030b104c5ed04d3f50145f902715d00a00701193300b0ab00c35608e30301f1b301205b00f98703b4bf0414bd08b4af1634ad1624a800149d00649b0080af0027f00009db0ed0005514002050161611ac0131af1601ab]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294477952 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294477952) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294477952 12 c_Sw_m5s3_4294477952 (by decide +kernel)

theorem lb_m5s3_4294477952 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294477952 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294477952 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294477952

def f_m5s3_4294936704 (x : Fin 5 → Bool) : Bool := (4294936704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294936704 : List ℕ := [0x1e88000000c70000000000000000000000000600000000c680000004b80000000046c0000398000000003940000438000000000000000f100224d7000000000b5daad368b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d000d183b2e040000000000000000013be9ce800000000000000000000009c00000002e0014a0000000000000000000000000000000002e4570000001a082a3c0000000000000d100000000000342000000000003b80000000000000d300000000000158010b67c2a130823617090dc1e080000740036cf500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000375b8000000000ec8e80000000000000009a000000000000000000003b80000000000000000000079800000000000000000000005b34801b6000000000000000000000000000000000000000000000000000000003900000550000000000000000430d36800000000000007080000000000000000000352000000000000000000002780000002a0000000000008e00000000000298000000108000000001480000000013ae700000000000000006443604302a148a04e00e4800746b41a0902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc4a401fe00e38009c000048e440000000007e004ac00000000001d58880122000000001d40000000000000230006300000000000000000067000000000000000000000000000000c80000000000000354768b38e2a000000000003eab7be00000032800ce8032a0000000000062f400000000000000001f16e000000000000022c000000000000000000ea000061d4164b1d8ac200a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc01b28fec76000002fd7c9f42800013c000000000000039800ee80000009cf037e00005c5300000000000000000000000000000000000008900000019f6f2a6dd6db600000009f3800000000000000d280000002f000000000000011a480038c00f3164017d835f1a57b5400241e1e5bc7c0fe190480c110a80c100a,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d62800006b8792100000000000001366c0000000000024ddc00000000000000025a920000000000000001d700000000000001c80000000fec7000000000000032e0000000000000000000000000000000002530195000000000001c40000000d08c0000000000016a2000000000000000000000000000000000015966ef0000000000000117572680000000000000355956c00000000000003051530000000022a735bc600000006b410000000ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a00000001835e6d000000000e400001ab0000000007b4dc00000000000000000266000000001be000026b3600000017000001e00000000c51900000000000000000000000000000000000000000000000000c6880000000a200002e60000000f2aa000000000003df480000000019e0000001a300003ce0000000f05d00000000000000000076b500000004c40000309c70c00005f9a0c30040d9d80bd5e400ba0073800000012c000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000552a400000ec000000000000000000840000000000000000000033800000000000000000003b000000000000000000000000d8000000002ac00000033200000000000000000000000000000000000000000009a00000000158000000000000900000add5c0000000009200000000000000000000000000000000000000000009000000000000aa80000001780000000000000000000058000000000000054c00001a0000000000000000a88003e000000000000000000007a796c15faf576b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b626af000000000002e38800000000000e900001bd006ec0000e680000d8c78000000000000000000000000002d12a0000000000000000019a000000000000000000000000000a000001bc0000000000025963c5000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a51b70000000000000000000000000000000000000000000000000000000000001c193ee000000000000000070c00000000000000000000000000000000000000000049a480000000000000000000000000000000000000000000000000000000000003720000000000000000000000000000000000000000000000000000000000000ddb599000000000000000000001380000000000000002e96f66a92ec000000000000000000001c5def0fb7d3e5f000000000000000000000000000000000000000000000000000000000000000040c662f1589c42c960ab5ab57370f8e64e1ce9c90032390000000000000007aa7532391bca8233194df51a8758c986565f95a0d83c014a2fbf40a020000292310801c0000a60581c0cbf8018401000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000001300000000f80000000000065000000000003c8000000000001d000000000cb000000000000000000000320000002900d000028f46208000000006980000000002e0000514260000000000b000028825005368604a80029e80000025e0000000e0d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e4000000098f400000023c000000176eb0000000002573fb600000000000001ec01da00000000000000012cec8000000000007e000000188b3000000000cc0000000000000000000000000000000000000008a2deb0000000000005c0000000e839000000000336a27e00000000000000034e0000000000000000a22b9e8000000000000033106e800000000000001b8713c0000001cc0000141df25000000009a58003c6f00000004400000012e4caf7c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294936704 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294936704

def c_Sw_m5s3_4294936704 : List ℕ := [0x10006e65a13f20aa0591071921ac0101ab1911a91901a718f1b10fd1af0d41b300f98705e0002f705c0ff0ff1a80101a70fe1b300f98705e0005b71b01ae1ac1aa0fe18e7010915b00901a60101a90ac5a310f6f218d0560070590ab6ee18c46106645304844f0471b10fd75507a7470657430501af0aa1ad10e1ab10d3560f71b300f05b00698705e4b50644a70404a30167f00009db1420002fb0ad05c10518b2fe0312fd18a2fb1892f91882f718730103f30303098705e0001b105c0fd1861b01430005973f20fc01415308f1550585490d35471853f90463f70205f101f5ef01b0ac0020ab0791570a21590cb15b08d15d00d60b05793301a6980d26960554ba0134a101249f00a0af0017f00009db1420004122a52050b00030fa1842ac0112ab1832a71822a51812a30456950c22a910c0006930030f91802040052070632030172010291ff0281fd0271fb0262090049db1420005eb4463f20ce01415b08c1590c91570a01550c815d00d9330c10070c21530a754517f2a20112ad10a2ab0ce2a91092a71082a51073f50f80006950030c217e93210b00917d15201415d17c15b10515917b15517a2a20112ad10a2ab0ce2a91092a71082a51076941791570d15441780003f50030f80fd34b0f734d0f834f0f93510fa35317735517620617598705e3590fc9db1420003560f717405800705703b05b00698705e0007065b646705c1041012a20112a90d02a71062a50ca0006b32ac2aa1010cf00803c54510515a0141530a315914d0030786a11042a304515d00d00700b6950ce0009324013f42ab1561540a31730080090051722a90566a31710030a96a11045510a80004012ab15900614d0a30080090050cd5440a70003f42a21530060020a317055916f15801415716e1550cc1530a300800900506200307815d00d00700b15b0a66a20566a108e0009324094024012a92a62a42a214c16d1560141530a35510a11550cc00800900306100507715d00d00700b15b0a51591036a90a469a0760009324094013fa2a72a42a214b16c1540141530a35510a100800900305f15d00d00700b0050601590cb1570a215b08d6b30ca6960550009324134013f62a52a214a16b5510a100800915201400305f0051021590c915d00d0070c21550c815b08c1570a06b31016940450009324134013f42a314916a2aa0112a91692a71682a51672a31660006d02ac14800705910005708b5a60c75a507505b00698705e0004564551ad05c1471650580070570c65ad0c559e0c405b00698705e00045d44e1ab05c14616405800705703b5b70ff59a08a05b00698705e00046744a1a905c14500705703b0590895b70fe59807405b00698705e0004674481a705c1441631ac0101ab1621a91611a71601af09f1b300f98705e0005971b014315f2fe0312fd15e2fb15d2f915c2f715b30303098705e0007243000fb0052030192010541ff0531fb0521fd0515f802d5fb02c5f302a5f101f5ef01b0ac0020ab07374915a3520fd3551590b10085eb14735114634f14534d14434b1433571582070fb20501a93205e4ab0184a800c4a30164a101249f00a49b0033590fc2090040af0017f00009db14200098705e01a2040052070fb93205e2030172010291ff0281fd0271fb0262090049db1420009875eb1470052030172010291ff0281fd0271fb0265ea0080b00020ad04474a1570ab07374915620501a93205e2070fa4ab0184a800c49b0032090040af0017f00009db1420009873511460052030172010291ff0281fd0271fb0265ea0080b00020ab0c37511550ad05074215420501a93205e2070f94b001c4a301649b0032090040af0017f00009db14200098734f1450052030172010291ff0281fd0271fb0265ea0080b00020ab02575b1530ad03673e15220501a93205e2070f84ba01349f00a49b0032090040af0017f00009db14200098734d1440052030172010291ff0281fd0271fb0265ea0080b00020ab02575b1510ad04f73c15020501a93205e2070f74ba01349d02449b0032090040af0017f00009db14200098734b14314f7ee14e44614d7ed14c05a14b7f100349a14a3f40c20060c193205e9861490ae1487f31477eb1467e91457e71447e51437e31420009db142,
0x103e75103545d0e36fd0b34090616a905b2aa0a15ad1175a51a91ae0103000311ad07d1ab07c1a907b2f90e41a70745b30925a305959d0ad6eb0695990892010544630414530481ff05344d02e1fb05244b02b1fd0514490332fb1055fb02c7570497470655f302a7410325f101f73f0365ef01b73d04f0ac0022ff1072fd0d61b10fd2f70ff0ab1082070373560f73030301b300f98705e4b703d4b001c4ab0184a70404a30164a101249f00a49d0242090040af0017f00009db1420000b005c0590030a101415511915308f5490d36980d22a40111570972a70a42a908e15b0dd1590a85581186a80616a00785500a94080b34000956fc0e36f40e145c03545402375003e74802d6010685f90192020052050a15ad1171ae0101ad07d3f90961b10fd5b30926ed11605d0212010544630411ff05344d02e1fb0521fd05144701e5fb02c7570495f302a7410325f101f5ef01b73b01d5970fc2ad01515d00d0ac0023f304a2a304520703793300e0ab1086930f96950c21ab1151a90e21a71143560f71b300f98705e4b703d4b001c4ab0184a800c4a30164a101249f00a49b0032090040af0017f00009db1420005a43012aa0b00590030a102374802d4550e15f90426f50954010a13fd1a82a50fa3ff0e05f71a75f51a641305f6b31010ac0022ad0150ab10893301a3560f74a800c4a70404a51a50af0017f00009db1420005a43012aa2050b00590030a11a41520141550df54f1a354d1a269e1a169c1a01570de9330c12a60112ad19f0090a115d19e00719d2a30452a908e15b0dd1590a86950c26a00785500a90004013fe3fc2aa2a40030a105b2aa1016a80616b205f2ad01540805a41205793301a2040052070370b107f1fd0dc1fb0db1ff0da2030192010d96280d860a0796000b25f80383560f74d802f4ba0134b001c4a800c2090047f00009db1420000ab00310805b2aa1016a80616b205f2ad01540805a41205793301a2040052070370b107f1fd0dc1fb0db1ff0da2030192010d96280d860a0796000b25f80380aa0d54661130580070571073f304a6930f91af0b17061126e71113560f705b00698705e4d802f4ba0134b001c4a800c2090047f00009db1420002ff05c0031070101ad07d1ab07c5b30925a30591a91451a714446304145304844b02b44903375704974706573f03673d04f0ac0020b10085eb0ce4470d55970fc1b10fd3560f71b300f98705e4b703d4a704049f00a49d02449b0030af0017f00009db1420006e64673f21ae0aa05c0590d50fa41305f2a40116b31012a908e2ab05b2a70a46a00786a80612ad01540004240805a93301a2040052030192010541ff0531fb0521fd05160003e5f802d5fb02c5f302a5f101f5ef01b0ac0022070370b10085eb0ce4470340ab0735970fc7510357490233f304a2a304545d07e4550676930f96950c26fd0946f50b03560f74b001c4ab0184a800c4a30164a101249f00a49b0032090040af0017f00009db1420002ff0570031070020ad07a0b10087540665eb0ce4600914470340560070591075a019c0ab02575b0224671045b70935b01101aa1086e70d63f304a5971436930f91b10fd7070ae7000d73560f705b00698705e4ba0134b506449b0030af0017f00009db1420002fd05c0030d60020ad0320b100874002e5eb0ce44c0ad4470d50580070571095aa19b59c07b1a80101a71080ab02575b0224671045b70fe1ad19a6fa1995971433f304a1af0af7070ae6e70d61b10fd6930f93560f71b300f05b00698705e4ba0134a101249b0030af0017f00009db1420002fd1aa05c00310819874f19745a1960ac0020b10085eb0ce4470345970fc3560f74af19549b0030af0017f00009db1420006fb5ab3f20aa0571090020ad07a0b10087540665eb0ce4600914470340560070591075a01945970fc7000d76e70d65b00903560f705b00698705e4b506449b0030af0017f00009db1420003f22fd1a70aa05c1081931ae0101ad07d1ab07c1a907b1a70745b30925a305959d0ad59908946304145304844d02e44903375704974706574103273d04f0ac0020b10081b10fd5eb0ce05d0214470d55970fc3560f71b300f98705e4b703d4a70404a101249d02449b0030af0017f00009db142,
0x17061042fb10d0580070570c62f70ff46602245c03505d06175a0257500c32f90e85b70935ad0c53560f730303005b00698705e4ba0134b001c7f00009db1420003001ab0ab08e01415509e15308456106c0080090050a13f90465f11b974002e44c0ad3f70205ef09d73e02b44a14515b12715912615712559c07b1a80101a708e05800705703b5b70fe1ad0755a40781b10fd4660224100eb15d00d00700b05d06175a0256080ea93301a00304a3560f71b300f05b00698705e4ba0134b804b4a101249f00a7f00009db1420003002051ae1aa0ab07801415308f1550585490ec5470700003f83f615c15a1581560050a100900906c0050cd5600845440a71520141551b81591b715b1b63f509c5ed12473c0331571234481441b10fd4660224100eb15d00d00700b05d06175a0256080ea93301a00304a3560f74ba0134b804b49d0247f00009db1420003002051a70ab08e10e2fa0312f911b2ff0b06f40e12fd0ae7061045b70bb1ac0101ab1151a711405800705708b1b10fd2f70ff46602245402305d06175a0257480731a90e23560f73030301b300f05b00698705e4ba0134a800c7f00009db1420005a43001ae0ab0780101af0391ad06a1ab0821a91221a71215d50435b512048408346403a77806f7580ba1b109b3560f71b300f98705e4d802f4b804b7f00009db1420003000ab05d0611b54300e90040090091b46d01482ad01500700b93301a62907f00304a4d802f7f00009db1420002050b105f0e55ed0e62040052030172010291ff0281fd0271fb02620706d5ea0080b00020ad01d73a01e4460215971431b109b05c0c13f50f80ab10830104a3560f749d02449b0032090040af0017f00009db14200000304a0101af0391ad06a1ab0821a90811a70805d50980580070570345971431b10fd44606305d06d4850e72060052030172010291ff0281fd0271fb02662907f5ea0080b00020ad04a20505f0ab1081b300f05b00698705e4d802f49b0032090040af0017f00009db14200030100304a04a3f20fc59602105c0616930f92020052070372010541ff0531fb0521fd05144701e0b10085fb02c5f302a5f101f5ef01b73b01d5eb06e3560f74ab0184a30164a101249f00a49b0032090047f00009db1420002040ad00304a0780560070590a141305f05d02144701e73b01d0ac0025970fc0b10e53f304a5ed0e66930f93f50f80ab1083560f705b00698705e49d02449b0030af0017f00009db14200030120500305f0052030172010291ff0281fd0271fb02620706d5ea0080b00020ad01d73a01e44602105c0c120501a30100e93203c2aa0112ad1b32a71062a50ca0090b954311f15a01415d1b21591b11551b01531af2a90d06b205f2a30456950c215711e5621ae5970fc3f304a0ab1086930f93560f749b0032090040af0017f00009db14200041300305f1ad7071ac46602275a0b860b0573560f74ba0137f00009db1420004123012050ad0570780101a907b1a70b659d0996ec0963f80d354808f1520141551ab6980d22a40112a70a42a908e15b0dd1590a800906c5601aa1570975581182ab05b6a80616a00785500a94100b71af04d4080b340009570409a5b406b6fc07e1ab1466f40671ad14746403a45c03545402345704c44f04744d02e75811d75003e74802d74b0447430507410322ad01515d00d0ac00293300e0560072a30450b10083000c11b10fd0590a10ab1086950c260911c6010685f90195eb0173560f71b300f05b00698705e4b804b4b001c4ab0184a800c4a30164a101249b0030af0017f00009db14200020305c0030610101a70b61a908a59d09959b0b51af0b41ad11b1ab0e86ec11a6ea0e42f80312ff1072fd0d644d02e44b02b2fb10574103273f0360ac0020b10085eb0ce4470340560073f304a5971430590a10ab1086930f91b10fd2f70ff3560f73030301b300f05b00698705e4a101249f00a49b0030af0017f00009db14200030005c0030c10101af0391ad06a1ab0821a90811a70805d50984850e72060052050e62030172010291ff0281fd0271fb02662907f5ec0e55ea0080b00a11b10fd3f50f81b300f98705e4d802f49d02449b0032090047f00009db14200005c0590030a100520505a203068600,
0x13560f730303098705e4ba0134ab0184a800c4a30164a101249f00a49b0032090040af0017f00009db14200075a3001ae05c05708e0052070632030172010291ff0281fd0271fb0262090049db1420005eb4462040940052070632030172010291ff0281fd0271fb0265ea0080b007875903a46509a7051c30ab0253560f74ba01349b0032090047f00009db14200075a4462ff20405708e11c60811d2020052010541ff0531fb0521fd0515fb02c5f302a5f101f5ef01b0ac0022070373560f74b804b4ab0184a30164a101249f00a2090040af0017f00009db1420007582040b00aa0780b95430f00080091540a30050a11571c22aa0112a914c2a714b2a514a2a314941205760a0b815b1c11591c075b02246703b5b70931aa0a940805a40004260003e5f802d75103574902345d07e4550670560070590ad7061126fd0946f50b06e71112fe0312fd0a83f509c5ed0ee2f90a41af08e2ad01515d00d00700b93301a2f70ff1b10fd2fb10505d0215970fc45704c4030714630413fb04e44d02e3f904644b02b3f702044701e3f308574b0445fb02c7570495f302a7410325f101f73f0365ef01b73b01d5eb06e0ac0020ab0780b105f00304a3560f730303005b00698705e4ba0134b703d4b001c4ab0184a800c4a30164a101249f00a49d02449b0030af0017f00009db14200030020501a1134670d50007076e63f21ae0aa05c0590ad0141551bf1531be55a1bd0080090050a115b1271591261571251a80101b10fd05d0215970fc40b0f23f90463f702044701e3f308560312b5f101f5ef01b73b01d5eb06e0ac00215d00d00700b1a70ad0b105f1af08e93301a0ab0781ad0a900304a3560f71b300f98705e4b30f14a101249f00a49b0030af0017f00009db1420003002051aa0570a90090050700090b95460585430f01540a31571232aa0112a914c2a714b2a514a2a314940805a40004260003e5f802d75103574902341205745d07e45506760a0b86fd0946f50b075b0222fe0314671442f90a42fb1052fd0a81b10fd2f70ff05600705d0210590895970fc45704c4030714630413fb04e44d02e44b02b3f70204490333f509c44701e3f308574b0445fb02c7570495f302a74103273f0365ef01b73d04f5ed0ee73b01d5eb06e0ac0022ad01500700b0b105f1af08e93301a0ab07859807400304a3560f730303005b00698705e4ba0134b703d4b001c4ab0184a800c4a30164a101249f00a49d02449b0030af0017f00009db1420003002051a70ad0a31550581570975470705580ef0040090090a96a905b2aa0112a914c2a714b40805a60003e75103545d07e2a514a6fd0942a31492fe0314120574000422f90a42fb1052fd0a82f70ff45704c4030714630413fb04e44d02e44b02b3f70203f509c3f308560a0b85f802d05d04374b0445fb02c7570495f302a74103273f0365ef01b5ed0ee5eb06e75b0227490234840bc0ac0022ad01500700b46703b45508b7240fb0b105f1af08e93301a0ab0785d406a5b70bb5a507500304a3560f730303098705e4ba0134b703d4b001c4ab0184a800c4a30164a101249f00a49d02449b0030af0017f00009db1420003002051ad0570a90cc1540a31570d15440cf0009324013f42ab2a62a40090a91101aa0101a912a5b30ed7021bc1a70905b10917000d746106675507a0ac0020b10085eb0ce1ad0c74470345a71290560070591286f61bb5970fc1b10fd3560f71b300f05b00698705e4b506449b0030af0017f00009db1420004624563f22fd1ae0aa05c0a80052070632030172010291ff0281fd0271fb02620505f5ea0080b00020ad0490ab0737560417490234620ed45508b5b207d5a50751ac0101ab0e87021ba1a70b659d0996ec11a1a908a44703459b0b50560070590696ea0e45971431b10fd3560f71b300f05b00698705e4b703d4a800c49b0032090040af0017f00009db14200044c44a2f91ae05c0a401e44602173b01d05c0b10ac0022fe0310b105f0ab0782fd0af2fb0aa2f90b42f70d459709f3560f730303098705e49b0030af0017f00009db1420003002051af08e0312ff0b12fd0af2fb0aa2f90b41ae0781ab08e2f70ff05d06130303098705e0003002050ab0780ae2fc0312ff0946fc0e3,
0x10436d01482ad01500700b93300e30001a00304a1b300f98705e0004851ae05d0300112ab03c2a90a62a70a52a508d2a308c15a0141590be1570bd15509e1530845611c74111c60040090091311b01435960215b512005c05145c03545402345704c44f04744b02b44903344701e46403a75003e74802d74b04474305073f03673d04f73b01d7580780ac0020b10086010685f90195eb0172020052050310ab06f1af0307790832ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f74d802f4b001c4ab0184a800c4a301649f00a49d02449b0032090040af0017f00009db1420004842060210530560070590985d40511ab1461ad1471b103f30001a05b00698705e00048446545d45645544e44a4481ae05c0511c55461303f70726eb0b559a08a1a80101a707459912f6e80863f40a32aa0112a90a62a70a52a508d2a308c15a0141590be1570bd15509e15308456106c0080090050e94310f37250bc4000956f406745402374802d5f90192020050ac0022070370b10085eb0944470340ab06f4100b75d405159714320503177908370409a6d01482ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f71b300f98705e4d802f4a800c49b0032090040af0017f00009db14200048446544a4481b01ae1ac1aa0570530101a90811a70801b300f98705e0005d41b01ae1ac1aa0510101ad06a1ab0821a90811a70805d50bc05600705912d1b103f05d0215970fc7240f34300f462812e44701e3f308573b01d5eb06e0ac0020ab06f7790830b105f30001a3560f71b300f05b00698705e4d802f49b0030af0017f00009db1420004842051ae03112e0ac0026290f40b105f20403175903a4310f346506b7250bc05600705d0300ab06f0590987790835d40395b504d30001a3560f705b00698705e4d802f0af0017f00009db1420004842061af0300080b00785eb0170ab0ba2020052010291ff0281fd0271fb0264b804b49b0032090047f00009db14200077875820620403100520301720505f5ea0080b00020ad01d73a01e44602159709f0ab06f2010291ff0281fd0271fb0263560f74d802f49b0032090040af0017f00009db1420007782061af05d03000520301720706d5ea0080b00020ab06f0ad01d77908373a01e48504344602105c0b12fe0312fd0af2fb0aa2f90b42f70d45d403959709f1ae05120501a2010291ff0281fd0271fb0263560f730303098705e4d802f49b0032090040af0017f00009db14200030001a0fb72512d05800705708e05d06d4850520b003720600520305120501a2010291ff0281fd0271fb0263560f705b00698705e2090049db1420003001ae05107f6280e70b00373560f74d802f7f00009db1420004852070520fd1b00101a90ac1a70905a30595b112c1ad1471ab14605800705d06145402346106645c03545704c45304844f04774802d75507a75003e74b0447470657430500ac0020ab0380b100805708e6010685f90195eb0173560f71b300f05b00698705e4b50644b001c4ab0184a800c4a70404a301649b0030af0017f00009db1420003002031ae0510545fb02c0ac0020ab0385f90d90b10085eb0294ab0184a800c49b0030af0017f00009db1420002010290da6000b20aa0020ad02a5f20530b10085eb0284b001c4a301649b0030af0017f00009db1420001ff0280dc60a0790aa0020ad01b5ee0510b10085eb0274ba01349f00a49b0030af0017f00009db1420001fd0270db60a0790aa0020ad01f5f00520b10085eb0264ba0134a101249b0030af0017f00009db1420001fb0260052030172010291ff0281fd0271fb02620706d5ea0080b00020ab0610ad01d73a01e4460215971431b109b20501a3560f749b0032090040af0017f00009db1420003001ae05d06109b05c0fd1b00fe1ad0bb1ab0935b603b46608e0003001ae05708e0214470345971431b109b05c08e75b0223560f70004663001ae05708e1c42fc0312f90a42ff08e2f70ff2fb1056f406745402374802d5f90192020052010541ff05344d02e1fb05244b02b1fd0515fb02c5f302a7410325f101f73f0365ef01b0ac0022070370b10085eb09444703459714320501a0ab0251b10fd,
0x14b703d4b50644b30f14ab0184a800c49f00a2090047f00009db1420002061ad0ab05c0080250c04490336e808673d0613f404515713d1550df54f0f63ff0e05f713e74604845205905800705703b46602275a0254000422040052030195f80380aa0020ad0495a20ac0040090b101700700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4ba0134a800c4a70402090040af0017f00009db1420005b62061a905c00802213b15801415b03c2aa0112a913a2a71d255f13615308f6af0f540f1d15490ec2a305415713d54f0f63ff1d07030ed2a50556970603f70726eb0b53f90966ed0991550516f310f0ab02575b02246703b5b70fe1af04d5b41225b212a1ad0755a40e21ab0c459f1cf59c07b59a08a46304175704905600705905945304844d02e44b02b44701e1b103f5a20ac00400974706574103273f03673b01d2ad01515d00d00700b93300e30001a00304a3560f705b00698705e4ba0134b703d4a70404a101249f00a49b0037f00009db1420001a90ad05c00804903c2aa01115a0a12a30542a90561590882a707615705d2a50556a306255308769b07754b05c6970604030713fb04e3f90463f70202040052030195f802d7490234550535fb02c5f302a5f101f5ef01b0ac0020ab0670b10170040092ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f74ab0184a800c4a30164a101249f00a2090040af0017f00009db1420005b62061a705c00805301720200520505f5ea0082010291ff0281fd0271fb02649b0032090047f00009db1420002060b101702b73f09d44a0695ee0206ea0723f60705460581540453f506173c03344814415705d54b05c3fb04e5f313c74204744e06705800740004205703b20400546602220301900400975a0255f803800700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4ba0134a800c4a301649f00a2090047f00009db1420005b62061a70ab05c00806703c15a0a12aa0112a305415913b2a913a2a51391571382a713755f1366af0f555b1356ab1343f90463f702040f13340b0f220400520306860003e75103545d05360312b6071ce0040095f101f5ef01b2ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f74b703d4b30f14b001c4a101249f00a2090047f00009db1420004552061a70ad05c00805302b73f09d44a0695ee0206ea0723f607054605815404515705d54b05c3fb0bf6ef0ab3f506105800773c03340004205703b44814420400546602220301900400975a0255f803800700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4ba0134a800c49f00a2090047f00009db1420005b644e2061a70ab05c00806705344903373f03673d04f3560f749f00a49d0247f00009db14200045d4551a70ad05c00805309c5ed1242040052030195f80382010291ff0281fd0271fb0264a800c49d0242090047f00009db14200073d3f52060ab06108c15a0141590c91550c815310b15d00d93300e30001a0002a315600805407a0ac0020b10085eb0ce7540664600913f31cd7001cc69310c40c13255c1cb5431ca2a80112ab05b6a80ef4080b32a70de2a50a22a30a05590971560454000953f50866e912f6fc07e6f40671550514470340560070590895b009059c0b65980740ab02575b0225971434671441b103f0040092ad01500700b93300e30001a00304a3560f705b00698705e4ba0134b506449b0030af0017f00009db14200073e45d4554481a705c0080530a62a80112a70a52a508d15a0141590531530a72a30455450cd6951022ab0a30040092ad01515d00d00700b93300e30001a00304a0004013f41561540080451c92a80112a71032a50cb2ad01593300e30001a0002aa2a215900805300520706320301720505f5ea0080b00020ad03274002e44c0996ec0963f80ec54811930001a2010291ff0281fd0271fb0263560f74a101249b0032090040af0017f00009db14200073e59d4461550aa05700505106a1ac0101ab0821a90811a70801b300f98705e0005d41b01ae0310e94311c80040090091311b00101ad06a1ab0821a90811a70805d5,
0x144a0695ee0206ea0723f607054605815404515701441205740805a4000422040052030193f501d60a07905800705706b46403a7580ba6000b25f803805d0430040095d40395b504d0090101ae00f48402100700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4ba0134b804b4b001c4a800c49f00a2090047f00009db1420002060ab0040c04490336e808673d06105800705d04305706b5d40395b504d46403a1ae00f4840217580ba30001a3560f705b00698705e4b804b7f00009db1420003f52060ab01d0d02a80112ab05b2a70de6b21e76a80ef0091e62a50a22a30a056311e5590973fa05c54a05d2ad01593300e30001a00041340915700501401e73b01d4460140ac0020ab02205d0435d40390b10174840211ae00f3560f749b0030af0017f00009db14200020600901001d73a01e0ac0024460140ab02200800f5b70101b103f05d0304840210b101730001a3560f798705e49b0030af0017f00009db1420002061ae00f0b770409a41106c46403a7580782050203f61300560070590c06e80863f40cf5600bd5471e55450d144903373d04f1560145ef01b0ac0020ab0220b101720705230001a3560f705b00698705e49f00a49d0240af0017f00009db14200048544605c00901414158114015a0144301e41590be15509e1530847241e356106c4100b770409a0560070591e26e61e146403a7580782050853f20b95eb06e5430230ac0020ab0220b101720705215d00d93300e30001a3560f705b00698705e49b0030af0017f00009db14200048544615605c00901411f15a0141591e01550f01531df15d00d93300e30001a0005431560230141590be1570bd15509e15308456106c4100eb15b1415811404300f46280d86080ea2040052030195f803815d00d93300e30001a2010291ff0281fd0271fb0264d802f4b804b4a800c2090047f00009db1420002060ab0090220fe1ad0bb1ab0930005b71b01ae0100c04490336e808673d0613f40451550df54f0f63ff0e05f713e74604815705d54b05c3fb04e5f313c45205974204744e1460580070570c645c0355ad0c55a207c7500c31aa0101a702d1ad0234000422040052030195f80380aa0020ad0251a90221b103f05d0304840210b101700400900700b93300e30001a2010291ff0281fd0271fb02600304a3560f71b300f05b00698705e4b001c4a800c4a70404a30162090040af0017f00009db1420005b62061ae00800f0535b70fe1af04d5b41211ab07c5a31de1b103f1ad02330001a98705e0002061a705c00802d0101a70531a90225b70fe1ab0251ad0231b103f05d03048402130001a1b300f98705e0002061ae0ad00802503c15a0a12aa0111590882a90562a50555530876a30626970604030713f90463f70202040052030682a30542a707615705d69b07754b05c3fb0bf6ef1dd60003e05600705905945304874706559e0c475103545d14644f0470040095fb02c7430505f101f5ef01b5a207c2ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4b001c4ab0184a70404a30164a101249f00a2090047f00009db1420002061ab0ad05c00802503c2aa01115a0a12a30542a707615705d2a505569b07754b05c6970603fb04e3f90463f70202040052030195f802d7490231590882a90565530876a306240313f6f712945514705600705910045704c74b0445f302a5f101f5ef01b0ac0020ab0255a60c70b10170040092ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e4ab0184a800c4a30164a101249f00a2090040af0017f00009db1420002061ad05c00802302b73f09d44a0695ee0206ea0723f607054605815401415b03c2aa0112a51391531dc2a30541571382a71376af0f555d13255b1356ab13440f13340d1db40b0f26071da6051d96031d87560417540667521d746209246012c45e1d62a90561590886a30625530874030715fb1d505800705708b5b207d5b01d45ae1d35a507574a04c4561474540237480732040052030190040095f80382ad01515d00d00700b93300e30001a2010291ff0281fd0271fb02600304a3560f705b00698705e,
0x10311af0395d50980580070570345971431b103f44606305d06d5ea0084850520b003720600130001a3560f705b00698705e49b0037f00009db14200000006b46403a0560070590ab7580786ee0bf20504e44f0473fa05c7430505f302a00400905d0435b504d0ac00254a05d0ab0040090105d40391ae00f0b101748402115600500700b93300e30001a00304a3560f705b00698705e4a30160af0017f00009db14200020600103c15a0a12aa0111590882a90565530876a306240313f3f90966f71286ed1162a70762a505545704c44d02e69b07769706074b0447410322a30543f70053fb0bf6ef0ab05800705700a44f04705d0437430500040095d40390ac0020ab0040090101ae00f0b10174840212ad01515d00d00700b93300e30001a00304a3560f705b00698705e4ab0184a30164a10120af0017f00009db14200020615600503c15a0a12aa0111590882a90565530876a30624030713f90465fb02c5f101f2a707669b0773fb04e2040782a505575903a69706046506b5f302a2a30540040095b504d0ac0020ab0040090101ae00f0b10173f70052ad01515d00d00700b93300e30001a00304a3560f74ab0184a30164a10120af0017f00009db14200020615605700a06944b02b05800705706b46403a75807820502073f0365ef01b6ea07205d0435d40395b504d0ac0021ae00f0b10174840210ab00430001a3560f705b00698705e49f00a0af0017f00009db1420003f720600509d73e02b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294936704 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294936704) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294936704 12 c_Sw_m5s3_4294936704 (by decide +kernel)

theorem lb_m5s3_4294936704 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294936704 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294936704 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294936704

def f_2 (x : Fin 5 → Bool) : Bool := (4293953664 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4293953664

def f_3 (x : Fin 5 → Bool) : Bool := (4294477952 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294477952

def f_1 (x : Fin 6 → Bool) : Bool := (18446743527187595264 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4293953664 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4293953664

def f_6 (x : Fin 5 → Bool) : Bool := (4294936704 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294936704

def f_4 (x : Fin 6 → Bool) : Bool := (18446743707576221696 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938201536902847212055166976 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (33 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104465__k8

theorem PEqualNP.Outside.V_meta_104465__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938201536902847212055166976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938201536902847212055166976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104465__k8.upper, PEqualNP.Outside.V_meta_104465__k8.lower_0⟩
