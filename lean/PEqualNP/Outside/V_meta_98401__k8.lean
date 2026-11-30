import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98401__k8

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

def f_m5s3_4034953344 (x : Fin 5 → Bool) : Bool := (4034953344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4034953344 : List ℕ := [0x155000000083800000047d300000828000000000000000000000000000000000004540000000000000000000000de00000000000000008f0037dbd90c823e00a9d4aa350a780000000000000000000000000000000000029548007a000000000000000000000000000000000000000000000000000000000000000002c60000000000000000000000000000000000000000000000000000000000000000000000000000001e600000000000000000000000000000000000000000000000000000176000000000000000000000000173000000000005b8000000000000000000000035a200000000000000b9000000000002da0000000000000000000000000016c00000000000000000000000000000000e6f0add640000a38005cb9000000000000000000000000000000000000000000000000000000000000000001500000000ec740000001f000000000000000000000000036db5000000000000000000000000000000000000000000000000000000000000160000000000000000000c100000000000000000000000000000000000000000000000000008e8000000000000000000000000000000000d680000000000000000000000000000000000000000007b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c08000000648000000000000000000000000000000000c0000000000000000000002fe00000000000000000000000000000000000000a400000442391800000000000002b800000061000000000000e40000000cc00000000000000000000000000000000020000000000000000000000000000000006d0000000002fc00000000000d98000144181d45e331c0e46e00a5000a4979248e4400000000000000011a00000000000000000000000000000001b58e0000000000000000000000000019f006740000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce0034400000034e00d18000000000000000000000000000034c00000000000000000000000000000000034b9ecd8031a000000000000000000000000000000000000000000000000000000000000000d78200000000000000000000000000000000000065c0000000000000000031800000000000000000000000012059218f4a200000000000429e000000000000002f8013e00000000000000000000000000000006122c00000000000000000000000000000000019c00007012cb24aac528001388c5429140000000000000000000000000000000000dc3113c00005880000b380000000000000000000001bb000000000000000000000000000000000000b35940000000000000000000000000000000000000000000000000006bc0000000000000000000000000000000000000000000000000000000000000000000000000000ba0000000000000000000000000005bc0000000000000b400000000000000004726c986a4c8000000002740000000009a004e00000000000000000000000007d8000000000000000000036e006080174b87626904e6168f80a0f0400c2209,
0x100000000000000000000000000000000000000000000000000010c00000000000000011a000000000000000000000000000000000000006a400000000000000000000000000000000000001a8000019e00000000000000000000000000000000000000000000000000000000000000000000019aa2ca3500000000000000000000000000000000000032c00000000000000000190000000000000000000000000049cc80112b634e390e7a0000000008c1b9500000000000000428f28ba70000000000000000000000000000000000c3c5c00000000000000000000000000000000000220000000250619a000000000001d0830000000150007400000000000000000000000000000000000000000000000000000001b90028cd800000000000003e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c800000000000000000000000000000000000000000000000000000000000000000000000000006b8000000000000000000000000000000000001f200000000000000000000000000000000000000000000000000000000000000000000000000000000000ba800000000000000000000000000000000000002e20000000000000000016b00000000000000000000000003fdf802c20000001080000000000000302e000000000000000006d6a000000000000000000000000000000000000c1da400000000000000000000000000000000000202000000000459a97800d9001740000000c800000000000000000000ad00000000000000000000000000000000000000000004000001a6d1004f676000000000000000000000000226000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008680000000000000000000236000000000000000000000000000000000000000000356000000000000000000000000000000000000000000354d000001260000000000000000000000000000000000000000000000000000000000000000000000000000000c0d5000000091000000000000000000000000000000032a00000000000000000000c880000000000000000000000000000000000000000003d8500000389c0482210000820000000000000000000021534000000001c2df9d000000000000000000000000061800000000000013c0000000000000000000000000008780000000000000009c800b64e6e800c662000000000004940000000000000000000000000000000000000000000000000003680000dd000000000000000000000000000002220000000000000000000000000000000000000000000000000000000000000000000003420000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b46f431f1180000000000000000000000000019800000000000000018f00000000000000000000000000032361425575ba80000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cac2e280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186c58000000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000000000000000000000000a2871b80000578421e0c05c3200002dcad4b4c204000000572b558a08000000000000000000003742a1b91c6e06f1200000000000000004fc0000004f80000000000000000000000000000000001a166805a3a56acc6942514c68332d4cc58428204a7cd40c00000000000000055ead55aa3c57ebd5d9dddeed5f2f1dd40710f04a13004c0cae5020080000978b01c1000002640b03818000099804000c0000000ab00000000000000000000058000000001e40000000000000358000000000000000000000000000000000000015d0000001770000000000042c00000000001190000000000000000000000348000000000000000000004900000000000000000000000000000000000000000000014000000000000000000000007e8000000003f00000000000000000025c0d000025b2c1a8000000000ac0000000000000004acfc000000001b000002547d00002520a9b4de701f0000000000000062760000000000000000ac0000000000000000000000000000000000000012868000000000007b00000000000000008a6c8000000000000000000000000000000000000000000000000000000000000000015f000000000005f400000000000000043800000000000000000000008e000000000000000000000000000000000000003580000000000000000000000000000000001cef500000000000000000000000000000000000000000000000000000000000000000000000000000cf7c640000000000000000000000000000000000c9dec00000000000000064af400000000000000000000000000146000024e0000000342600000000054de4b000000000000001fdfe4f0000000000000000000000000000000000b0bc6200000000000000006c40000000000000002bdfc0000000001298800b87400000004b000000000a48024c000000000000000000005700000000000000000000000000000000000036ca600000000000000000000000000000000022400000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4034953344 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4034953344

def c_Sw_m5s3_4034953344 : List ℕ := [0x100c49b0092090030af0017f00009db1280005eb35405c05d00400800305c00915b5430eb0006923f32a615700605c03e00807655004b15600715512c15312a69315a15d0060070052a31292a512b1590be0009324013f32a715a12d15900800800505d00305c5430990006923f32a415500612c03e0080bd55006915400715312a6931581570ee15d0060070052a31291590bc0009324013f32a515a12b15700800800505d00305c5430810006923f32a215300612a03e0080ed5500981520071550bb1570ec15d0061590ba0009324013f32a315a1291562a803d2a71552a51542a31532ad00a0009322aa15b0e50750aa0026290b80b101b43108200800800505d5800265430b915a0071571291530e415912a1550e500305c15d0060070053f20749330242040040ad0732070df20302e2010321ff0371fd0381fb0366930724d800b49b0092090030af0017f00009db1280005eb4212ab0e40750aa0026290b80b101b43108200800800505d00305c0070053f20749330242040040ad0732070df20302e2010321ff0371fd0381fb0366930725800225430b74d800b49b0092090030af0017f00009db1280005eb2ab15912a0250aa0025f90430b101b40103e00800800505d00305c0070053f20749330242040046930720ad0732070df20302e2010321ff0371fd0381fb03655004b5430eb4a800c49b0092090030af0017f00009db1280005eb2ab1571290250aa0025f90430b101b40103e00800800505d00305c0070053f20749330242040040ad0732070df20302e2010321ff0371fd0381fb0366930725500695430994a800c49b0092090030af0017f00009db1280005eb2ab1550e50250aa0025f90430b101b40103e00800800505d00305c0070053f20749330242040040ad0732070df20302e2010321ff0371fd0381fb0366930725500985430814a800c49b0092090030af0017f00009db1280005eb2ab1530e41522aa03d2a91512a71502a514f2a314e0006d02ac0e314d45014c6f114b3fd0715f504e3560dd4a502a7f00009db1280007453012050ab0570e214a1aa00e1a70801af0b61ad0551a90971b300d9870640002fe2fc2fa2f82f61b005d0e11495d504a05c0679870640004854313011b10e002c2f70b42fd07f2ff0b23010671b000e1af0511ad0965d51481ab0421a903c1a70502fb0ea2f90e95a50686f50b54551474851465f91450580100570de05d14444614362901e0b001a3560dd30302b1b300d05b00f9870644d800b4a800c7f00009db1280005eb2070df02c2f70b42f90e82fb0b32fd07f2ff0b23010671b000e1af0951ad0b11ab0941a90b01a70935960e730302b1b300d98706400044705c0570de0e534b0dd34d0df34f0e23510e33531423551412061409870643590e49db1280003560dd00420302e1fb0181fd01620101d1ff0175ea0110b00020ad0e60ab01975a0927490703520e535112a34f0e034d0de34b12935713f2070e135503b2050249320644bb0914a800c49b0093590e42090030af0017f00009db12800098706400420302e2010321fd0161fb0181ff0175ea0110b00022050240ad0660ab01934f0e034d0de34b1299320642070e375209074906f4b304f4a800c49b0092090030af0017f00009db12800098735112a0041ff0651fd03a1fb0395f504e6220330aa0020b10115eb12a20313e20113d0ad07e7440e02050249320642070e24d20154a502a49b0092090030af0017f00009db12800098734f0e00242040042070e193206420302e2010321ff0371fd0381fb0362090039db1280009875eb34f12a0041fd03820101d2030201fb0181ff0175ea0110b00020ab04977313c34f0e07450de0ad0af74013b20502435307035106f34b1299320642070df7480214d20154a107d49b0092090030af0017f00009db12800098734d0de0041ff0371fb03620302020101d1fd0165ea0110b00020ab04977313a34d0de7441390ad0ae73c13820502435307035106f9320642070dd74801f4d201549d07c49b0092090030af0017f00009db12800098734b1291377ed1367ef1353f213444613300613205a1317f100949a13093206498612f0ae12e7f312d7eb12c7e912b7e712a7e51297e31280009db128,
0x149b0092090030af0017f00009db1280007496ff5995962fb0aa0590bf0cb2fe02c05d04a2f90895d40511ae00e1ab0751ad09c1a70e42f70b41a90b84840314540131b10b22fd06e2fb0857780307480193560dd30302b1b300d9870644d800b4a800c7f00009db1280006fe3000ab0750b82f90a605d0484540137480195a403c3560dd9870644a800c7f00009db1280003001b01a90ab0b80886f50a005801005d0552fe02c0570792fd06e2fb0ca2f90a55a505830302b05b00f9870640006fe4553002f61ad09c03d2a50a42a30a32ab06a2a90876ca0a26a00832a707600200800903e00503555004b54c04c1560071550991530811590733f302f5eb05c15b0c92ad00a15d00600700542a0534000433ff0563550473fd07193302420400420701a0b101e6280751ff0c85f70575f504e6030c774604074404175205f45206d45007845e0a10580100570866f50a005d0482fe02c1fd03a1fb0394540132030462010451b10b22fd06e2fb0856220337480195f80252f909f5ae1035a40425a20845a005e3560dd30302b05b00f9870644d800b4d20154b304f4a800c4a70344a502a2090037f00009db1280006fe3002f61ab0ab0750bf54e09c00400800904454309900306b57b0c300042b3fe3f215500609908154204400800800306b00503557b09d54c09b00042b3fc3f21530060810e405705247e03f7720495cf0c63560dd4d20157f00009db1280003002f61b01a70ab0e400800306b00503500904457b09d54c09b54308115200715718a15b1891551881590733f302f5eb05c15d00600700542a0533550473fd0719330242040041ff0655f504e74404120701a4500780b101e1fd03a1fb03920304620104505801005d0805a009e6280756220335f80253560dd05b00f9870644d800b4d20154a800c4a502a2090037f00009db1280003002f61b01a70ab0560e404805c1025a40501a600e1af0c51ad0c41ab1011b300d9870640004552f71b01a80b40b42f602c2f90e82ff0b22fb0b32fd07f30302b9870640006fe3001b10b200800306b0050bf00904457b0c354e09c5430991540071530b83f90ff5f11877400c244c18615718515b18459c1831590733f302f5eb05c15d00600700542a0533550473ff0569330242040041ff0c15f705774604045206d05801020701a0570520b101e47e03f1fd03a1fb0392030462010456280757720496220335f802505d0975cf06c5a20773560dd05b00f9870644d800b4d20154a800c4a70344a107d2090037f00009db1280003002f81b01a90ab0b81825480fa00400800306b00904457b09d54308100042b3f83f21530060b800715509c15704c1530c054f0bf54d0355451000040080030b82ab0744290f741f1814130f640b18040717f40517e3f517d6210f561717c60b0f460317b5ff17a5fd1793ff0565f71783f90ff5f11773fd07115d0060070055f50fe5ed0fd4d10f14c71764bb0914b304f4af0fc4ad0fb4a70344a502a4a107d49d07c7f00009db12800093220515a1580ad0080741756ab1742a803d2a50ee2a30ec55a1732a70761560071530b81550e42ad00a15d00600093240a4064043fe3fc3f82aa15a1580080030b81722a803d2a71716a717069f16f55616e2ad00a2a30bb2a50bd54e09c0009324063fe2aa1550080030e416d2a803d2a716c2a516b6a516a69d1696991682a30ed5541672ad00a54c09b5480fa0009324043fc3f82aa1530080030b81661520071571651551645790f956f1630020080050f86c80f36be1626b20f215d00600700500093242841e4122ab15a1580080740080030f90050f84290f74130f66210f560b0f40ac0020ab0255f904340105d6c80f36b20f26a106a2aa03d2a90f05781610090442ad00a0070052a70be2a50bc2a30ba55109a5430b74d10f14bb0914a800c0af0017f00009db1280009323f22051590b00731600040080030830006a055040100800605d0820080f058002215800715312a15705c15512c6930ef2a803d2a512b2a712d2a312915b0e52ab0e442015f4300b861815e3f20744000436280755f80250aa0020b115d0ad0732ad00a15d0060070059330242040042070df20302e2010321ff0371fd0381fb0364d800b4c815c4a8,
0x16d00e32ad00a15d00600700593303b2070df35405c20302e20103262901e5ea0114d800b49b0092090037f00009db1280007490b10360100570790590884540701b107f6f50542fc02c2fb0ca2ff0592f90a52f70c45a505830302b05b00f9870640006ff3001ad05c0ca00715b02615902215702915502815302758101c0020080050146d00e32ad00a15d00600700500901b43102d93303b2040042070df35405c1ff0371fd0381fb03620302020101d62901e5ea0110b00020ab0300ad05b35306235106177903173a05a48504a4460605d40965970b11ac00e1af0b61ab0421a903c2ff0595a50483560dd1b300d9870644d800b49b0092090030af0017f00009db1280006ff4551b01a605d0b600715902215702915502815302758101c0020080050146d00e315b0c92ad00a15d00600700500901b43102d93303b2040042070df35405c1ff0171fd0161fb01820302020101d62901e5ea0110b00020ad05b35306235106173a05a4460605970941aa00e1ad0585a41981af0b61a909705c0700ab01934f02334d02134b01f2ff0592f907b1a706f7490133560dd1b300d9870644d800b4a800c49b0092090030af0017f00009db1280006ff4543001b00700042070df2050bf1ff0171fd0161fb01820302020101d5ea0110b00023530d23510d00ad0a877303f73b04d74604047f0524470de4520a70560100590685cf06c5a403c5a20771a800e1af1081ad0ca1ab1076f21062fa02c2fd0700ab01934f02334d02134b01f7490131a706f2ff0592f907b2f708b3560dd30302b1b300d05b00f9870644a800c4a703449b0092090030af0017f00009db1280006ff4543001b005c07000e1ab0421a903c5a50680580100570701ad1057490131af0d13560dd1b300d05b00f9870640006ff4542fd1b01a605c0700042070df20302e2010321fd0161fb0181ff0172050bf5ea0110b00020ad0706fa19773b04d0ab01934f02334d02134b01f1af0d11ad1054470de3560dd9870644a800c49b0092090030af0017f00009db1280007486ff2fd1b01a605c05707000715b02615902215702915502815302758101c0020080050146d00e343102d2ad00a15d00600700562901e00901b9330244d800b7f00009db12800073a2050b10bf1965ab1951a800e1ab10345b1945af19374f19245f05f7530663560dd1b300d9870644b304f4af0fc7f00009db1280006ff6fb1b01ae1ac1a60ad05707000715b02615902215702915502815302758101c0020080050146d00e300901b43102d2ad00a15d00600700520400493303b2070df35405c2030201ff0171fd0161fb01820101d62901e5ea0110b00020ad19174c19045818f6f818e2fc02c2fb0ea6f518d3510d035309277303f75b0cf47f0524670ce05601034f02334d02134b01f05906874901345506f0ab0e45b718c5a818b05d0802ff0592f907b2f708b5d308c5cf0c65a40505a009e5980cd5970933560dd30302b05b00f9870644d800b4ad0fb49b0092090030af0017f00009db1280006ff3001b01a706f00715b02615902215702915502815302758101c0020080050146d00e300901b43102d2ad00a15d00600700520400493303b2070df35405c1ff0371fd0381fb03620302020101d62901e5ea0110b00020ad06675205f45e0cc0580100570866f50542fc02c2fb0bf35307035106f2ff0592f907b2f708b74807a3560dd30302b05b00f9870644d800b4b304f49b0092090030af0017f00009db1280006ff5d25ce5a15995964553000aa05c06f00715b02615902215702915502815302758101c0020080050146d00e300901b43102d2ad00a15d00600700520400493303b2070df35405c1ff0371fd0381fb03620302020101d62901e5ea0110b00020ad07e74404145008a0560100590bf35307035106f6f01043560dd05b00f9870644d800b4a502a49b0092090030af0017f00009db1280007496ff5d25ce5a15995962fb0aa05c0bf00715b02615902215702915502815302758101c0020080050146d00e300901b43102d2ad00a15d00600700520400493303b2070df35405c1ff0371fd0381fb03620302020101d62901e5ea0110b00020ad06675205f35307035106f45e0cc3560dd4d800b4b304f,
0x11ad07b7121a071019f05d0382fe02c1b10b20ab0752fd06e2fb0852f70376ff0243560dd30302b1b300d05b00f9870644c510a49b0092090030af0017f00009db1280003002f81ae03800715b02615902215702915502815302758101c0020080050146d00e32ad00a15d00600700500901b43102d93303b2040042070df35405c20302e2010321fb0181fd01662901e1ff0175ea0110b00020ad06675205f45e0a105801005707b71a11034f02334d02134b01f74901345509c0ab0752f70376ff0245ae0d63560dd05b00f9870644d800b4b304f49b0092090030af0017f00009db1280003002ff1ad05c07b0042070df20302020101d2050bf1fb0181fd0161ff0175ea0110b00020ad11335309276e11275b0cf35109047a1114670ce7530d45ca19e5b719d45f0d30ab07573b04d6ff0244470de3560dd4cf0d549b0092090030af0017f00009db12800071b34e34c34a3001ad05c05707b0042070df20302020101d2050bf1fb0181fd0161ff0175ea0110b00020ad11376e11247a1115ca19c3530d235109077303f73b04d7530d471a11047f0524470de45f0d32fe02c05601034f02334d02134b01f0ab0752fd06e2fb0850590687490132f70376ff0242f90a65cf06c5a403c3560dd30302b05b00f9870644cf0d549b0092090030af0017f00009db1280007134543001a905c0700b26ff0243010671b000e1a90771ab05e1a70cd5a306d5a107859910f1ad05845304045104144910e5a40887470a874507e73d0ae0580100ac0020570860b10361af0cb6f50a074807a3560dd1b300d05b00f9870644a70344a502a49d07c0af0017f00009db1280004552ff0aa05c06f0042070df20302020101d2050bf1fb0181fd0161ff0175ea0110b00020ad10d76410c47010b5c019b35309275b0cf4670ce5b719a35109073b04d7530d44470de45f0d305601034f02334d02134b01f0ab0750590687490136ff0245a40423560dd05b00f9870644c510a49b0092090030af0017f00009db1280007114543001ab05c05900715b02615902215702915502815302758101c0020080050146d00e32ad00a15d00600700500901b43102d93303b2040042070df35405c20101d2030201fb0181fd01662901e1ff0175ea0110b000234f02334d02134b01f0ad05b35306235106174901373a05a4550484460605a40425970941aa00e1a90971ad0551a70801b10b20ab0752fd06e2f70376ff0243560dd1b300d9870644d800b49b0092090030af0017f00009db1280003002f81ae05d03800715b02615902215702915502815302758101c0020080050146d00e32ad00a15d00600700500901b43102d93303b2040042070df35405c20101d2030201fb0181fd01662901e1ff0175ea0110b00020ad05b35306235106173a05a44606005c10234f02334d02134b01f7490134550b45970931a600e1af0c51ad0c41ab1011a91991b10b20ab0756ff0243560dd1b300d9870644d800b49b0092090030af0017f00009db1280003002f70370b32fa02c2fd07f1b00241af0372ff0592f907b2f708b30302b9870640006ff3000240d12fc02c2fb1082ff0592f90892f70c530302b9870640006ff3001af03703d2ab06a2a90872a50a42a30a36a00836ca0a22a707600200800903e00503555004b54c04c15600715b0c91550991530811590732ad00a15d0060070059330243ff0563fd0715f70575f504e74604074404145206d4500785a20845a005e1aa00e1a90b83f302f5eb05c40004342a0533550472040041ff0c81fd03a1fb0392030462010456030c76220335f80250aa0020ad06675205f45e0cc0580100570866f50542fc02c2fb0371ad0ca05d0b61a706f20701a0b103674807a4540702ff0592f907b2f708b3560dd30302b1b300d05b00f9870644d20154b304f4a800c4a70344a502a2090030af0017f00009db1280006ff3001b01ae0240100570a70591094530404510417470a874507e0ac0020ab0b85a20771a800e1ab1076f21066f01043560dd1b300d05b00f9870644a70344a502a0af0017f00009db1280003002fb1b01ae1ac1a60b005c03700715b02615902215702915502815302758101c00200800501400901b43102d2040041ff0371fd0381fb036,
0x100715704c54d03500403b15b02c1530811590733f302f5eb05c4000433550473fd03742a0532040041ff11c61311b76211a46e1195be1a25a20841aa00e1ad04f1a70591a90381fd03a1fb0392030462010456220335f80250aa0020ad02b20701a0b103615d0060070059330123000243560dd1b300d9870644d20154c31184a800c4a70342090030af0017f00009db1280007491b01ae05902b1174530407470576f20a95f60563fe09915400715704c54d03500403b15b02c1530811590733f302f5eb05c4000433550473fd03742a0532040041ff0655f504e7440414500785a009e1fd03a1fb03920304620104520701a6220335f802515d0060070059330123000243560dd4d20154a800c4a70344a502a2090037f00009db1280001a70b00ab0590590404521177470576f20a95f60563fe09915400715704c54d03500403b15b02c1530811590733f302f5eb05c3550473fd03742a0532040041ff0c86030c775205f45e0a15ae0d64000d720701a1fd03a1fb0392030462010456f40884540130b10366220335f80255a505815d0060070059330123000243560dd4d20154b304f4a800c4a70342090037f00009db1280007491ad0ab05904f00715704b15506955103e00803b15d00693301230002400042b40115a15815200403b0762a603d2a50a42a30a31560071550c36ca0a22ab06a2a90876a008357a06b0020082ad00a15d00600700593301230002400042b40115a15815200800403b03d2a50a42a30a32ab06a2a90876ca0a26a00832a707600200800903e00503555004b54c04c15600715509915b02c1530811590733f302f5eb05c3ff0564000433550473fd03742a0532040041ff0c15f705774604045206d5a20771fd03a1fb0392030462010456220335f802520701a2ad00a15d0060070059330123000243560dd4d20154a800c4a70342090037f00009db1280001a90b00ab05903810945104174504e5f40716f008e3000243560dd4a502a7f00009db1280003fd2050ab05903706a6a005d0090442aa0e555108d5430b90070059330123000240004013f215b02c06675205f45e0a15ae0d61ac00e1a90775a306d4530407470a81ab05e1a709e5a107845104174507e3560dd1b300d9870644b304f4a70344a502a7f00009db1280001b01ae0ad05902b0246fe02b00030002401005711605910f44d0c244910e7410af73d0ae59c1155980cd0ac0021a600e0b10361af0891ab09f1a90a66ec1141ad09c74807a05d02c2f802b2f70374540381b10b20ab0753560dd1b300d05b00f9870644a107d49d07c0af0017f00009db1280006fe30002b0042070df20302e2010322050bf1fb0181fd0161ff0175ea0110b00020ad0af7400c244c11659c1151a600e1ad0a573b04d4470de0560100590b56f40e91b10b21af0891ab09f1a90a66ec1140ab01934f02334d02134b01f6ff02405d02c2f802b7490133560dd1b300d05b00f9870644a800c4a107d49b0092090030af0017f00009db12800045430003800715b02615902215702915502815302758101c0020080050146d00e32ad00a15d00600700593303b00901b43102d2040042070df35405c20101d2030201fb0181fd0161ff01762901e5ea0110b000234f02334d02134b01f0ad05b35306235106174901373a05a4550484460605a403c5970b01a800e1a70801b10b20ab0751af0891ad0a51ab09f6ff0242f70372f802b3560dd1b300d9870644d800b49b0092090030af0017f00009db12800030005d02c00715b02615902215702915502815302758101c00200800501400901b43102d6d00e32040042ad00a15d0060070051ff0171fd0161fb01893303b34f02334d02134b01f2070df35405c20302062901e74903620101d5ea0110b00020ad05b35306235106173a05a44606005c0cb2fe02c2fd06e2fb0855970951ae0380ab0752f70376ff0243560dd30302b9870644d800b49b0092090030af0017f00009db1280003002f802b0042070df2050bf1ff0171fd0161fb01820302020101d5ea0110b00020ad10d76410c3530d23510d047010b77303f73b04d47f0524470de0560100590685cf0c65c01a15a40501a600e1a90701ab05934f02334d02134b01f74901345506f,
0x100f9870640007495815744854012fa2a42a20560030470511ae00e1ab0421a903c1a70505d504a1ad0555a504805c01005902b1b10e043001c0020080051b857a1b70570da48403147e03f4540137780307720497480190aa0020ad0372050341530c05451b62fd05420701a15b08d15909a6f40630b103871f0d958002955004b6d00e32ad00a0070059330123000243560dd1b300d05b00f9870644d800b4d20154a800c0af0017f00009db12800042a40115700804000715704b15506915d00693301230002400055015a15815203b00715704b15506955103e0080740ac0020ab03362305342b02c0b103815d0069330123000244d20150af0017f00009db12800040120515a1581520340511ae00e1ab0421a903c1a70505d504a1ad0555a504805c01005902b1b10e04840314540137780307480190aa0020ad0740090445430d805702c3f302f5eb05c35504743001400403b2040342fd0546f40630b10386d00e32ad00a9330123000243560dd1b300d05b00f9870644d800b4a800c0af0017f00009db12800042b40115a15815202c02c1af08f1ad0581b10e05a40794840314540137780307480190aa0020ad0740090445430d83f302f5eb05c3550474300146d00e32ad00a9330123000243560dd4d800b4a800c0af0017f00009db12800042b20515a1581520b005700502c0722aa03d2a90ef69212c15400715704c2a31292a512b2a712d54d0353fd08e6f108a5a005e1aa00e1a708c1a906c1af08f1ad0585d20ad5ce0525a407905601005d0e12fb1202f911f2f711e6e611d3f20342ff0a045104174504e05902b5f40651b10e01fe0044840314820ac47e03f1fd03a1fb0394540132030462010457780307760ab7720496220337480195f80250aa0020ad0374300142fd05420701a00403b6f40630b10386d00e32ad00a15d0060070059330123000243560dd1b300d05b00f9870644d800b4d60aa4d20154a800c4a502a2090030af0017f00009db12800042b40120415a15815203400715b02615902215702915502815302758101c00200800501443102d00901b2040041ff0171fd0161fb01834f02334d02134b01f2070df20302e20103262901e7490365ea0116d00e32ad00a15d0060070059330123000244d800b49b0092090037f00009db1280004010b103800e1af0511ab0421a903c1a70505d504a1ad0555a504805c01005703405902b1b10e04840314540137780307480190aa0020ad03720701a2fd0544300146d00e32ad00a9330123000243560dd1b300d05b00f9870644d800b4a800c0af0017f00009db1280006f542b3f220415a1581520b00050341b52020042011b41fd1b31fb1b261f1b11ff0655f50fe5ef1b05ed0fd4cf0d54a502a49f1af49d07c2090037f00009db1280002062040ad0370404520a77470576f20a95a20845f60c13fe09915400715704c54d0353fd08e6f108a5a005e4510411aa00e74504e1a708c1a906c1af08f1ad0585f40655d20ad5ce0525a40791fe0044820ac47e03f1fd03a1fb0394540132030462010457760ab7720496220337480195f802515d0060070059330123000243560dd1b300d9870644d60aa4d20154a800c4a70344a502a2090037f00009db12800042b3f22062041b015a1581520ab0570050340565f70577460404520a76f20a93fe09915400715704c54d0353fd08e6f108a5a20845a005e1aa00e1a708c1a906c5d20ad5ce0524510414820ac47e03f7450e27760ab7720490aa0020ad0740090445430d83f302f5eb05c35504715d0060070059330123000243560dd1b300d9870644d60aa4d20154a70340af0017f00009db12800042b2051b01ae1ac15a1581520b005700502c1ae5671ad15400715704c54d03500403b15b02c1530811590734171ac3fd0373f302f5eb05c35504742a0532040041ff11c61311b60f1ab1fd03a1fb0392030462010456220335f80250aa0020ad0e676211a75e1aa75a1a946e11946a1a84661a74000d76f40885be1a65ba1a55b61a45a508f1ae02b20701a4540130b103615d0060070059330123000243560dd4d20154c31184bf1a34bb0914a800c2090030af0017f00009db1280007491b005902b06d4530407470575f60563fe099154,
0x101005d0075800060570136d00e32ad00a0070059330123000243560dd05b00f9870644d800b4a800c49b0092090030af0017f00009db12800044700300800301c0050140090db4310e01b000e1af0511ad0961ab1231a91221a71215d504a4840317780300aa0020b10155971270ad05b73a05a5800066d00e32ad00a0070059330123000243560dd1b300d9870644d800b49b0090af0017f00009db12800044705d00700715b02615902215702915502815302715d00693301230002400058000600715b02615902215702915502815302758101c00200800501443102d00901b2040041ff0171fd0161fb01834f02334d02134b01f74903620302020101d2070df35306235106162901e5ea0116d00e32ad00a15d0060070059330123000244d800b49b0092090037f00009db12800073b5960b105d01501344701500005701312705c0de5960e70004470570150435f81262040370ac0020b102c0ab01934f02334d02134b01f7490134550866f50d740101520701a73b04d3000243560dd4a800c0af0017f00009db12800044605701302e2020042010322050bf1fd0161ff0171fb0185ea01149b0092090037f00009db12800073a34e34c34a2060b102c01a0b10115eb0df3560dd49b0097f00009db12800044620701a02f2040370ac00220701a0b10115eb05c3550dc3560dd49b0090af0017f00009db12800073a3f30aa0251257251244840317780300aa0020ad03720502f5eb05c3550dc3f20444310825430b758002215800715704b15506915309815b02555103e00801520701a0b103815d0069330123000243560dd4d800b0af0017f00009db12800073a40105701502f2040375eb05c0ac0023550dc0ab03073b04d7790314470de48512505601005902a1b106705d02520701a6f40630b10384001be6e611d55108d3f20445430b97251244310825800263000243560dd05b00f9870644d800b0af0017f00009db12800015b00902507a4540b574902b3560dd0006f51b005902a0e12ff1bd2fd1bc2fb1202f911f2f711e1b10db0006e705d00902500e1af0511ad0961ab1231a91221a71215d504a05c0100570da71f0d947e03f42b06b77204957b09d05902b1b10e04840317780307480190aa0020ad03343001c58002715202c00200800502515909a15b08d55002a20701a0b10386d00e32ad00a0070059330123000243560dd1b300d05b00f9870644d800b4d20154a800c0af0017f00009db12800040100801507420403793301230002400020615a1580ad00803303d2a70be2a50bc2a30ba15800715b0e52ab06a2a90876a005d15704b1550691530982ad00a15d00600700593301230002400055040100802a0742040370ac0020ab0256f008e6e81bb3fc0353f410054c09b5440c020701a15202c0b103815b08d15909a4300146d00e32ad00a9330123000243560dd0af0019db1280005514010080050250651fe0042050e25f504e74404145008a5a005e1aa00e1a906c1a708c1af08f1ad0585ce0525d20ad5a40794820ac1fd03a1fb03920304620104505601005d0347760ab6220335f802505902b1b10e020701a48403147e03f4540136f40630b10387780307720497480193000243560dd1b300d05b00f9870644d800b4d60aa4d20154a800c4a502a2090037f00009db1280006f16e94314010ab0250020ab0300ad05b77903173a05a48504a4460605d40515970951ae00e1ad0551ab0421a903c1a70502fd0545a50480b103674807a3560dd1b300d9870644d800b49b0090af0017f00009db1280006f56e94551b005d0340511ae00e1ab0421a903c1a70505d504a1ad0555a504805c01005902b1b10e04300140040080030472a50bd2a30bb5751ba2fb1b95800281540071570400570da48403147e03f4540137780307720497480190aa0020ad03720503471f0d942b02c00903e55003b2fd05420701a6f40630b10386d00e32ad00a15d0060070059330123000243560dd1b300d05b00f9870644d800b4d20154a800c0af0017f00009db12800040115a15815202c0511ae00e1ab0421a903c1a70505d504a1ad0555a504805c01005902b2fd0541b10e04540136f406343001c6d00e32ad00a9330123000243560dd1b300d05b,
0x100800301c0050144310e04840317780300aa0250090db3f21bf1b000e1af0951ad0b11ab0941a90b01a709359606005c00173b04d4470035800066d00e32ad00a0070059330123000243560dd1b300d9870644d800b7f00009db1280000000011b106705801005701330002405b00f98706400005c0010435f81262040370ac0020b102c0ab01934f02334d02134b01f40106374902b6f502a20701a73b04d4470033000243560dd4a800c0af0017f00009db1280001b005900100800301c00501443102d00901b2040042070df62901e20302020101d1ff0171fd0161fb0185ea0110b00020ad05b35306235106173a05a0ab01934f02334d02134b01f74902b1b1067058]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4034953344 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4034953344) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4034953344 12 c_Sw_m5s3_4034953344 (by decide +kernel)

theorem lb_m5s3_4034953344 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4034953344 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4034953344 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4034953344

def f_m5s3_4286611584 (x : Fin 5 → Bool) : Bool := (4286611584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4286611584 : List ℕ := [0x1000000000000000000b18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c000000000000000000000000000000000000000000000000000000000000000000000000000000256000000000000000000000000286008b8000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148000000000000000000000000135000000000004d00000000000000000000111179267d3d9e000000000000000000001160000000000000000000000000008a0000000008b00000000000000000000146a250a823c0000000004400000000000001ee008cb1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000087c3a1a000000000000000000000000000001500000000000000000000182005580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e0000000000000000000000000000000000000000000a100000000000000000000282000000000000000000001980000ac0000000007c002340d8642c0000000000000000000000000000000000003600000000000000000000ac0000000550000000000005a000000000a9540000000b141400000000000000000000000000000000000000f50027c5228138984a007f800000000000000000001fcfd7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063649fcfc00000010c004100000000000242005f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d22aed5aaa00000000000000000000000000000000000000000000000000000000000000000000000000000024923001c13800000000000000000000000000000460000000005640157ae0000000000000000001f4f8000000000b56557c0000000000000000000000004a5e8f3793c5e0000000000000000000ad00000000000000000000000000000000000000000000000000000000000000000000000000000b07900294d000000000000000000166288e40000000028c00a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28000000000000000000000000004e400000000000009c002cacca9578cf10001d15f0a84800000000000000000000a0003300000000000000000000000cd23000000000418000000000009e52000000000002a8971b830340a098101e07,
0x1000000000000000000000000000311dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127000000120ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f000017c007d8007678000000000000000000000000000005911a0000000000000000000000000000000000000026000000000168000000580000000000000000000000000000012a6d000000000001de000000000000000000000000000008e46e5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c000000000009880070000000000000000000000059c00000008d4e000000000000000000c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a38000000000000000000000000000000000000026e0000000000000000013600000004500000016900000001e00002d0008eb014c000000000000000000000000000000000084890000000000000000000000000000000000001622000000000000000042001180000000000000206000044800006d8000000001c8000000320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000072389c00000100000000000000000000600000001d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec000000000e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000075394000000000000000000000000000000034800000000001c6000000000000000000000000000002580000000000000006f80094000000000000038400000000000000000000000000264000000000000000000000000000000000000003d000009b00000b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e801975b189ec0000000000000000000000a4cbcb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c000bd000000000000000000000000000000000000000000000000000000000000000000000000000000000624b89a61000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049a512500000000000000000000544000000002a00000000000000000000000000003d1f000000000000000000000000000000000000000000000000000000000000043800000000000000000002a6000000000000000000000000000000000000007b47c000000000000000000000000404e24881274000000000000076000000000000000000000deed7725526924800000000000000000000000000000000000000000000000000000000000000014cd898369b8d600422069f4c42a029d4b41d36940000000000000000000099acd64b1582e972b85b980be5e8ac50aae873ba404000035868960c80c00006a8d8120e00001b0110801801136c804003200000005400000000000000000000000000000000000000000000000000000000000000000000000004000000000000003c00000001c0000000000015c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d400000000000000000000009d8000000004e8000000000400000001a80500001a6d200000000000048000000000e60000344280000000002e00001a000000019e186e375bc00000000000000018c434c8000000000000000628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000543a00000000000000008200000000000351589c0000000000000000b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4bb000000000000000000000000000000000000005000000000000000000027e0000000000000000002100000009a000016800000002c0b00000000000000000000000000000250568e0000000000000000750000000000000000911d19400000041c000023802c2000000000000000000000000000246b80259040000001000000000000000000000000000007d3e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c800000000000000009e3f,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4286611584 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4286611584

def c_Sw_m5s3_4286611584 : List ℕ := [0x10b375305173f0460ac0030ab00a0b101993300120401835608f1b300805b00d9870334b30344a800449f02d0af0027f00009db0ce0005f83001b01a81590231231ae0091ad1221b30089870330005a51b01aa1a81a60251211ac0091af1205af11f5c307645f07547302f75305176706935608f1b30089870334c701b4b30347f00009db0ce0001b01aa1a81a60ad05902309e3f307100200600911e0050195ea02369302400700593300120401849b0177f00009db0ce0000b10190a22aa00b2a90a12a70a02a509f2a311d2ad01093300120401800069302400b2a90b22a70b12a50b02a30af15a0961570ae55111c2ab0ad6cf11b1590ac57f11a40111942f1185f90996270982ad01015d00f9330012040184d60534a80047f00009db0ce0000b10050190192070912030282010271ff0261fd0251fb0245ea0230b006e49b0172090187f00009db0ce0002040180ab2000192030aa1ff0a91fd0a81fb0a75fb0206150585f30745f10390ac0030ab0d020706e35608f4c50564ab01f4a30724a10132090180af0027f00009db0ce0002040b006e0192010ab2030aa1ff0a91fd0a81fb0a75fb0206150585f30745f10390ac0030ab0d02050cf20706e0b10235eb0953f711741e0a66be1166971152a600b2a51142a31139331123f51112ad11015d10f42303715b0575730a454509d2ab02e2a90481590736a00a500901d56e03835608f4c50564ab01f4a30724a101349b0172090180af0027f00009db0ce00055140115615500309510e1fe0191fd10d1fb10c20310b20110a61a01c5f800a4ca0074a80042090187f00009db0ce0002062040ab0d00030ad0550ab01c61602961b01e4ca0074c701b0af0027f00009db0ce00042241f2050b00cf10915401215310800055015c15a15815609610700400600303742201e61a01c0aa0030b11065461055ef1045730a41540121530a35450950ad10315d00f0070059330012040192070912030282010271ff0261fd0251fb0244ca00749f02d49b0172090180af0027f00009db0ce0005eb3f63f415a15815600809500b2ab0a22a90a12a70a02a509f6920710020060051022a30541520122ad01015d00f0070053f209e9330012040192070912030282010271ff0261fd0251fb02415509d2090189db0ce0005eb5453f415a1581560080951011a80091af1001ab0471ad0701a709c1b30089870330002fe2fc2fa2f82f61b005d0940ff5d40fe05c0529870330004854313011b10920362f906d2fb06c2ff06b3010522f706a1b00091af0fd1ad0fc1ab0fb1a906f1a709b5a50fa2fd09a7230f95d30f805800e0570914550f74830f605d0f54460f45f90996270980b006e35608f3030351b300805b00d9870334d60534a80047f00009db0ce0005eb2070910362f906d2fb06c2fd0972ff06b3010522f706a1b00091af0f31ad0f21ab0f11a90f01a70ef5960ee3030351b300898703300044705c05709109634f0923510943530ed3550ec34d09134b08f2060eb9870333590959db0ce00035608f0192030282010271ff0261fd0251fb0245ea0230b00030ad0697660ea0ab0157490e93520963550e83510d234f0d134d0d034b0cf3570e72070e62050019320334c701b4a800449b0173590952090180af0027f00009db0ce0009870330192030282010271ff0261fd0251fb0245ea0230b00030ad0517520e50ab0157490e42050019320332070944b30344a800449b0172090180af0027f00009db0ce0009873510d20192030282010271ff0261fd0251fb0245ea0230b00030ab01476b0e30ad0937440e22050019320332070924ca0074a501149b0172090180af0027f00009db0ce00098734f0d10192030282010271ff0261fd0251fb0245ea0230b00030ab01476b0e10ad04673e0e02050019320332070914ca00749f02d49b0172090180af0027f00009db0ce00098734d0d00192030282010271ff0261fd0251fb0245ea0230b00030ab01476b0df0ad0907400de20500193203320708f4ca0074a101349b0172090180af0027f00009db0ce00098734b0cf0dd7ed0dc7ef0db3f20da4460d90060d805a0d77f101749a0d69320339860d50ae0d47f30d37eb0d27e90d17e70d07e50cf7e30ce0009db0ce,
0x100015700803c03e05c0825c408147403f1aa0091a703d1a903c7680401b10260aa00330105c0ad02a4220cf5f401a41e0223fc0410040060030176a102e2aa00b2a705f2a90522a505e2a305d56e05054c04f1af0801ad07f7170300b10192ad01000700593300120401835608f1b30089870334c803b4a50110af0027f00009db0ce0002fb1570080560091af0851ad0621ab0475c503e5c70631a703d1a903c05c00e1b102605906105703a30102447302f43004347602147403f45401640000c76704d62804276a0147680407480155f800a0aa0030ad02a6160294220cf5f401a41e0223fc0410040060030176a102e2aa00b2fb0302a705f2a90522a505e2a305d56e05054c04f7160ca71205b6f504c0b10192ad01000700593300120401835608f1b300805b00d9870334d80314ca0074c803b4c701b4a80044a50110af0027f00009db0ce0002ff1570080550091af0851ad0701ab0475c503e05c00e05906105703a71205b6f504c2fe0362fb0522fd0552f90282f70271a703d1a903c1b102630102447302f43004347403f45401640000c76704d6280427680407480155f800a0aa0030ad02a6160294220cf5f401a41e0223fc04100400600301756e05054c04f6a10480b101900700593300120401835608f3030351b300805b00d9870334d80314c803b4c701b4a80044a50110af0027f00009db0ce0002a915700805206305c0845c60621ac0091ab14f1a703d1a903c1b102630102443004347602140000c62804276a0145f800a0aa0030ad02a4220cf5f401a41e0223fc04156e05054c04f1af0830b101993300120401835608f1b30089870334d80314ca0074a80044a50110af0027f00009db0ce0002fd2a91570050550030ab0400ad04676903f73e04947503e44a05905c0825c408159b0c91aa0091a703d1a903c1b10261af0801ad07f0b101993300120401835608f1b30089870334c803b49f02d0af0027f00009db0ce0003002fb2a915705214e1ae0091ad14d1ab14c1b30089870330002f91b01a81a602814b1ae0091ad14a1ab1491b30089870330002f71b01a81a60270251ab0c81a907e1a707d5a40775c604e05600e05d0942f705a0590611b109272207947302f4840c742e0c647602145401676704d7780c56260c476a0147480150aa0030ad0557121482fb0302f907a2ff04c2fd06071605c6160296f40c30b101920401835608f05b00d9870334d80314d60534ca0074c701b4a80040af0027f00009db0ce00043142341f4013010240a54000170006a000800301700b2a91472ab0c16ab1466bd0c240b0bb41d0c06030ba6150582a705f2a505e2a305d56c14555a1440ac0031560240ab00a15b0231590175f900c0b10192ad0109330012040184c50564b30344a80040af0027f00009db0ce0004000080030170a656e0381540121531436be14256d0c26bc0c12aa00b2a90244071414051405ff13f5fd13e2a713d2a513c2a313b41f02941d0c06170556150580ac0030ab00a6a10bf5f900c5500960b10192ad01015d00f9330012040184c701b4c50564af13a4ad1394a80040af0027f00009db0ce00040015a1581560030241381540121531375571365551356a61346a413315d00f9330012040180004064042a915a1581560030241322aa00b2a90b22a70b12a50b02a30af2ad01093300120401800015b0080230251ab0be1a907c1a707b5c307659d04b5a40bd05800e05d0941b10274471312fb0302f907a71605c4221302fd0bc6ff12f2ff05b71312e05703a6f512d2f705a72207942e12c4540167480b347302f76706944d04a74109073b12b6ce0ad6c212a3000233f307157e0ac41f02940b0bb6170556030ba0ac0030ab00a2aa00b5f900c2a90b92a70b82a50b72a30b65720780b10196930242ad01093300120401835608f05b00d9870334c701b4b30344a80044a101349b0170af0027f00009db0ce00040015900800301712905c0525971289870330004463f23011b10271271a80231b10269330012040180005f830015902306d2f80362fb06c2fd0972ff06b2f706a3030359870330003001b10261265af0b51ae0091ad0b459a05905c00e0590230570775a50251ab1251a712445401645f07544b049748,
0x108b76602f1aa0255a40bd47206105800e05d00805703a2fb0307160ca71205b47403f6f504c2fe0277680402fd0341a70281b102600901d42201e45401640000c61a01c7480155f800a0aa0030ad02a55009615703c0b101915d00f00700593300120401835608f05b00d9870334ca0074c803b4c701b4a80044a50110af0027f00009db0ce0003001a815a1580080091af0851ab0471ad0705c503e1b30089870330004752fc2fa1b01a81a605d0080bf4010956a001700200600904455315d00502b5480cc15401215302a3f902c5f10394030325500965fb02015703c15d00f0070059330012040184ab01f4a10137f00009db0ce00015a1580ad02a0892a400b2a708a2a904869908769d0883fd01a5f502a2a30542ab02e6a001700200600904455306654c06500502b4030323f902c5fb0205f10395480452ad0100070059330012040184ab01f4a50114a10137f00009db0ce00015a1581530ad02a00b2a708a2a50892ab02e2a904869d0886990876a00172a305400200600904400502b4030323fd01a3f902c5fb0205f502a5f10390ac0030ab02855306654c0655480451520121550861b102615703c0b10192ad01015d00f0070059330012040184ab01f4a50114a10130af0027f00009db0ce0003001a715a15802809b5a508e05c00e05904b59c07b44d04a7410645f002c3f802b00400600901d55009605704e00303715b0571590cb47602142201e45401640000c5c707d57306755306654804576a01461a01c7480155f800a15703c15d00f00700593300120401835608f05b00d9870334ca0074a80044a10137f00009db0ce0003001a71530ab02804673e04944a0590ac0030ab04076903f47503e05c0825c408159b0c91aa0091af0801ad07f2fa0362f90282f70271b10260b101935608f3030351b30089870334c803b49f02d0af0027f00009db0ce0003002fe2fc1a81a602707647302f76704d61602941e02200400600309556e0381540121530413fd01a5f508d74406845008c05800e05703a00901d42201e45401640000c61a01c7480155f800a0aa0030ad0345c20be5ae15c59e15b05d0475a008b1aa0091ad03d1af0831a704f2fb03071615a6fe0bc1b10265500966f506015703c0b101915d00f00700593300120401835608f1b300805b00d9870334ca0074c701b4a80044a50110af0027f00009db0ce0003002fd1a815a15803404100400600303757306754c0650070059330012040180004233fc15300804115905600e05908c5a008b1aa0091b115845f0753fb1571ad1561af0b51a91551a71547530514510687450935f307420401835608f1b300805b00d9870334b30344a50114a30727f00009db0ce0006ff5af59f0ad05c03400b2a708a2a50892a904869d0886990876a00172a305400200600904400502b4030323fd01a3f902c5fb0205f502a5f10390ac0030ab04f05d09c5440a35431532ab1522f705a72209a57306755306654c0655480451520121550861b10266f506015703c0b10192ad01015d00f0070059330012040184ab01f4a50114a10130af0027f00009db0ce0003002fd1a715a15804f0645f002c74004a3f802b44c04b54804500400605800e15201200303705703a00901d55009615508642201e45401640000c15b0571590781b102659c07b61a01c7480155f800a15703c15d00f00700593300120401835608f05b00d9870334ca0074a80044a10137f00009db0ce0006f45725455423001a70ab05c04f06347602176a0140aa0030ad04673e04944a05905c0845c606259b0b40b101935608f9870334ca00749f02d0af0027f00009db0ce0002fd1ad03d0030ad0200ab00a5fa0325f900c40204440101d00803c5531515500ae0b10192040184ab01f4a80040af0027f00009db0ce00015703c06305c0845c60621ac0091ab1501af0832fc0362f90282f70271a703d1a903c1b102630102443004347602140000c62804276a0145f800a0aa0030ad02a4220cf5f401a41e0223fc0410040060030176a102e2aa00b2a90522ff0552fb0562a505e2a305d56e05054c04f2a705f0b10192ad01000700593300120401835608f3030351b30089870334d80314ca0074a80044a50110af0027f00009db0ce,
0x10030ad0200ab00a5fa0325f900c4021684011670040060030176a102e2aa00b2a90b90090092a70b82a50b72a30b65520cb55107315800815b0070b10192ad0100070059330012040184ab01f4a80040af0027f00009db0ce0000000cf41e1664230cd57207856f16515800815b0070b101920401800000900901c61b01e0aa0030ad0205fa0324020444230cd0080235720575531640b10192040184ca0074ab01f0af0027f00009db0ce00015b00706845016374508d6f01625f401a3fc04105800e15201205701305d09415501b2fb0302f907a2f705a2ff04c2fd0601b109241f02471605c7220796f40c34840c743004342e0c647602145401630000800901d7780c56280426260c476a0147480151a900955009642201e40000c61a01c5f800a0aa0030ad02a15703c0b101915d00f93300120401835608f05b00d9870334d80314d60534ca0074a80044a50110af0027f00009db0ce00015a15800802200400600309556e03800901d15703c00700593300120401800055141e40115501b0251ab0c81a707d5a40775c604e0004774551b01a805701303700200600502b5730675480451520121550093f71613f902c5ef1605f106473e04974004a44a15f44c04b05800e05d08e05704e5c707e5a406f59c07c59a15e00901d47602142201e45401640000c76a01461a01c7480155f800a0aa0030ad02a55009615703c0b101915d00f00700593300120401835608f05b00d9870334ca0074a80044a101349f02d0af0027f00009db0ce0001a915a1580090cc54902b3f902c5f106474004a44c04b05800e05704e05d08e5c707e5a406f59c07c1a800830102443004347602145401662804276a0147480150aa0034220cf0ad02a41e02215b02300400615907300901d00309556e03815703c0b101900700593300120401835608f05b00d9870334d80314ca0074a80044a10130af0027f00009db0ce0005514013f615500902941e02200400600309556e0381540121530413fd01a5f508d74406845008c61704d5a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4286611584 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4286611584) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4286611584 12 c_Sw_m5s3_4286611584 (by decide +kernel)

theorem lb_m5s3_4286611584 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4286611584 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4286611584 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4286611584

def f_m5s4_4287135872 (x : Fin 5 → Bool) : Bool := (4287135872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4287135872 : List ℕ := [0x10000000000002cc002cd6f400cf00027c9e00000000000011f00044000430000000000000000013c0005400000000000000000000ad46b83045000000000000000002c7002c8000000009d000000000000000002e800000000001082a22400000000000000000000000000000000000000013a0016600000000000000000000000d300228000000000000000000000009b0025600000000000000000000000df0025800000000000000000000c4cf1c5400000000000000000001f9000db0a3b207400000000000000000000e30004700000000000000000000000990002b00000000000000000000c487582d5900000000d70000000000820676583800000000000000000000000ca0000000000000000000000000c44798557000000000000008700000b0917528370002308881084320021c0023a002398e2378da3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d74000000000000000000000000000000000000000000000c516e645c897258950000000000000000000000000000000000000000000000000000000000000036c000000000000000001ed001d0001e5000000000000000ceebd49c000000000000001ce00163000009a80000000001d9001cf00000001e6000000014f631300000000000000000000000000aec0000000000000038b0000000000000000000000000000000000000000000000025200000955e4000000000000000000005900078e84000000027d000004cc0000000000000025d00000d0400000000000000000c2c000000000000001ad83d8b0cc5a215926418e00000001ec00266001de3ec0000000000a6e8400000f800103000000019dc1c0000129000000000000086818000000023491000000000000000000000000000000000d100000000000024800000c091d369ff64d9163d8d001b2002228862087e1e00000000000000000000000000000000000000000000000000000000000000000003a7e98000000000000000000000000000000000000000000000004f56f000a81fdd648110000000000000000000000000000000000000000000000eac00000000000000000001750026e0000000000cfc00e063d000000000000123003228cb210000000137000000026b000000008ee7b29e779c0000000000000000000000000000000038f000000000000000000000000000000000005d1e800000000008a7a035000df226000000000032c005800000000000003dc000026f00000000004b0000000000000001691f07717c7600000e6400001393880000000ea800d8c90000fe00000ceb2871cc96a64200000ea79f5e400144a40000000000003003a6ff000000000000000000a100000c94e5459153915c002d0b3ec0afe00000000000000000000000000000000000000034f000000000000000d38000031ac64000000000000000000034d00262da91c46d0700000000000000000000000000000000000000000000000000002450000000279ce0000000000000000008fc000000000000002460010600000000000000000000000000000000000e240000000000000000000000c8e570000000000000000000000000e48007500000000b6000001d500000c280000000001fa172676a15700000001581b40000000000840003e000000014e00000000009e8006659400000000000000000000001e1781d7000dc2c4b02bc937d82e0901a02c19014070441c05809,
0x1000000000000000000000024dc63170000000000a8c0000000001490f00066000002a8a891acd000000d200000000000000000000000000007db8400000000000000000000000011e8420d000000000000182a7e9c0006052197000000000000000000000024c00000000000000000000a78000004986f160000000000000000029b00069b06c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf1f8009c00000125491c000000000000000000000000000000000000000000000000000003ae00000000000000000283001dd0000000397000000000000000cf800000005fc0000000003a3000000000000000000000025e000000026c0000000000000f40000000000000000039a00000000000000000000000000038dba80000000000000000000000000000000000000000000027c00383000007a4000000000180000000000035800001000027fbb000000000000000000001dbb7c0000000000000000000251000000000000000000000023b0c000ec4bb58800000000013f00000da000001e7e0800000a9b8b65000000017800282000f30037e00000003980000000053b976200000000005dd7600250000000000000000000000010f000000000000000000000000000000000000000000000002f3002f2bc6f0bbeee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031dbec0000000000000000000000000000000000000000000000000000000000000000275000000000000000000009d000c78000000000277001bac7c0000000001eb0000000000000000027600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300000c6c00000000039100000000000000000000000000000000000000005a0cc9ca2589223001ab000000031c000000017dd9800002800000000388dfc00000000000000104d840000000586330000000000bf000000000025c000000000000000000003a1b48ab0500000002b1ac2afabaad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d5319b0000000000000000000000000000000000000000000000032d0032c0000000000cdf800000000000000000000000000000000032e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b462400001880000000000000000004f18c000000000000000ab00000002b30006100000000000000000000002b20000015c0000000000000000000268d600000000001fdc430fc3b0d002d1002d3c9d0a6c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1c00000000000000000003a400000d20000000000000000000000000000000000000000000000000000000000d24000000000000003140010c080000fc0000000beadd0000000000000000000000000000000000000000000000000000000000000000000000003a800000000000000000000000efd545500000,
0x1000000033d002be0017e4980000000000002f7a2000000000000000d7cf576800002dc000000012f3cb9b001fc0000000000002bc000000000000000000000038cba400000000000000000000000000000000002715adef0000000000000003fdc6404000000000000000004d27ebb4000000000000d7b4097ee000000000000024f00000003093799c0012acd4d9000460a400d5800da6733e502000000000000000788c0202e3002db000000012e91d4000306b6800000005cca5106e481c00000000024e00000000000000000000704b585800002c45680000000a1c00000c4c980000000c0c008740000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500000000000000000000000000000000000000000000000000000a7000008600000000000b6000000000000000000000000000000000000000000000003ad0000000000000000000000000003844ef9500000000000023c00000003969000000000c81bc48a30000000000000000e1d36a040000285904000038633b940000000000000000000000000000000000000000e3800000000000000000000000000000000000000000035400000000028600000000aa0000000000000000000028e31000000000000000000d0e40000000000000000004ac00000001ec00000eec11b5001673ac009ec00003673f5ac00000003ac003647a86c7c000001b644800df78546400000000013e003605c452484000000000000bf8003a800bf4000000000000968a200000000006ee9732000000000011469800000002c800514000000000000000000000000000000000000000000000000034c00000000000000000000d2c000000000000000000035700000000000000000000d28000000000000000000026151a889a4000000082a530000000000000000000000000000000000000000000000000000000000000000000000000000032a90c00000009e00000000000000024acd80000000000008f800000000000000000cae4400000001fb0006a0000067c000000000000000000000000000000000000000000e280000000000000000000000000000000000000000007080000000000000000000000000000000000000000005b4000000000000000008254b000000030c000000000000000000005598a00214000000006224800000000000031cac0000000000b5400b5c5922c0000308000000000067800000008159a00000b583b1e800000000000000000000000000000000001df001d80000000000050c120c00000007f913002d26bc00b500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6c00000000000000000000000000000000000000000000000000000010e160004373000332cc400a829d0000000000000000000000000000000000000000000000000000000000000036d0000000000000000000000000001650000000000000000000000000002ca6f800b380000000002a1000000012800000000000000000000000000013100000000000000000000000000012d8460e00000002a90000000000002c500000b240000000000000000000373b9c00000000000000000000000000000000000000000000000000000016a0000000000000000000000000000bc000000000000000000000000000135bac00000000000000000000000016eb7800,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c05a4000000000000000000000000000000000000000000000000000000000000000000033986552000000000000000000000000000000000000000000000000000000000000000000021a54c0000000000000000000000000000000000000000000000000000000000000000000550000000000000000000000000000002f90000000000be00000000bdc00002f60000042e34420a050f24000001c1ca000001bc00000000000000000000000000000000000000000000000ae6b7adab8aa800ebc0000000000000000000000079f7ab2ab7d1f37c9f1001cb00000504000000000000000000000000000000000000000000000000000000000000000000000000000007e2ba1284b1384d130501c888198651917cded7b5e8000037ade400003780000000000000000000000000000e6575116cd555462d39e2c8aef52e4ed3b0e16dda768e17bd3b00000000000000005120480e01809a284da068771dc36f00372696a4a96a603ea703431179050e8b7002903602c7d40a04000002910b41806c000029205c030565b002930100204800000ad004001c4000000000000000000000000000000000000000343000000000000000964000000000000d640000000000000034200000000000000003000000000000000000000000000000000a60000000000000604000000000000000be00000000000000012000000000000009400000000000033c0000000000000e400000000000025000000000002f000000000000000000000000000000000bf0000000000000780000000000000002680000000000003180000000000002b800000000028f0200000000a3a8d1d00000000000000d400000000000009c0000000a301f0000000000000c3000000028b04c0000000a280600299a529a374000000000000001ae56c0000000000000000000000000000000000000000000000000000000000000000344ddc00000000000000000d1400000000000000000d680000000000000000000000d18b30000033400000001b83400000000000000000000000000000000000000000000000000a5400daf760000000000d500000249721d200000b2c000025400000001842700000000001c40f5d1000000000000000dd7744c8000000061c00001863c16c00000b18000000000000000002e00000000000000dae6000000000000000000000000000000000000024b725d3000000000000000716273f0000000000000000006e0e0000000000000000001dc54000000008bc0000185730000000020800000ba00000000560980000000002656a8fa0000000000000007351826000000004240000142229b900000001470000070d5e1cc0000000000000018357c00000000022e00000308402d00000000038000006817400000006c00000000002d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035c000000000000000000000026384800a24006573323c8c000000000000000000000000000296000000000000000000000000000000db80000000000000032f3d9ee00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026dd4752980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d43534e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4287135872 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4287135872

def c_Sw_m5s4_4287135872 : List ℕ := [0x10130080080031446f82941b328d1b128c1b528e0050b18a61f13690031bb001bc50ac0070c000054a50c1442cf1b80061b72ce0006f81ba1b41b21b02942cd5892cc46c06f2be00a2c12cb7e32ca9902c92bb0222b90212b70802b50202b30317bc00d46e18163404760f0052c3009a26000cc72890005df2bc10b2932c85812c746c06f2be00a2c12c67db2c59882c42bb0222b90212b70802b50202b30317bc00d46e18162c09360f0052c3009a26000cc72890005d72bc10b2922c30b41f340f04d40d04c40b04b41104a4130492680182651fe2670d926319226119025f18e25d18c7660c326b017c710d70005b950c0af1fe2c256214946c06f2be00a2c12c196b2c02b30317bc00d46e18160f0052c3009a26000cc72890005b82bc2ba2b82b62b410b29119746c06f5710da2be00a2c11f82b30317cb0817bc00d97814846e18161c00760f0052c3009a26000cc72890005c72bc2ba2b82b62b410b1f819646c06f5681952be00a2c12079711475bf2062bb0222b90212b70802b50202b30310ae01b2bd1077c21467bc00d0b119410a0107960c476d20510506d1070c153c14551320499b05796c0486eb1066c019346e1810b301ac710d763e00b61501e61101260f0052c300910900fa26000cc72890005e85bb2671b10b400929001936900336520336320235f201361200000bc43661b928f2bf6f91440020080050b18a61f13690030090130070c06bb0af000bc454a50c1b528e2be6f91440020080050b18a61f13690030090130070c06bb0ae000bc454a50c1b328d0080031440050b18a61f13690030090130070c06f81ff6bb092000bc454a50c1b128c2bd78c2bc0b001b0af0c37671fe0b301ac710d70005de5b92650b428b2bb7842ba0b001b0af0c37671920b301ac710d70005d65b92630b428a01b0b10d80af0c37741917671900b301ac710d70005c65b92610b41f701b0b10d80af0c377418f76718e0b301ac710d70005c65b925f0b41f501b0b10d80af0c377418d76718c0b301ac710d70005c65b925d0b41f41f741602d4152b941902cc710d700041241040e40c40a2690b41f30061b70b01b50af1b30ae1b10926ba0820040081b91430091f20031fd1bb00100701150c0d98691fc000bc47673672c12671f201b0af1fb0b10d878718b77418a52d1fa51a1896da1056c91f91b80061b72b81b12b71b52b61b32b55d82b436518835f18787b2b33630608732b236105686f2b15c71f87cb0817dc18610a01d0b514246e1810b301ac710d762f03861c007a26000cc72890003672c12671ba0091f22b03660193652af3632ae3612ad35f2ac0008a63681f11f741602d26801841510426703941902c26b017c710d7000bc541241040e40c40a26426226025e25c0b41f01f546b2ab4692aa4671f34651f24631f14611f046d1f62c02a9c710d74711f4cc728900046e18100a2bb0222b90212b50202b30312b706e7bc00d10a01010718598a2a81050559792a74681f546b2a646d2a52bd00c2bf00ebc402bc1a0d72c12a446f2a346128a46328b46518146728c62f03861c00760f0054711f42c300910900fa26000cc7289000c710d700a2bb0222b90212b50202b30312b706e7bc00d10a01010718497a2a21050559792a12bd00c2bf00ebc402bc1a0d74651812c11f361f0ad61c00760f0052c300910900fa26000cc7289000c7146728c00a2bb0222b90212b70802b50202b30317bc00d10a0101051839912a01071419721812bd00cbc402bc1a0d72c11f22bf14063404761702660f0052c300910900fa26000cc7289000c7146518100a2bb0222b90212b50202b30312b706e7bc00d10a01010506d99b29f46518197329e10718296e29d2bd00c2bf00ebc402bc1a0d72c11f163e00b6130c260f0052c300910900fa26000cc7289000c7146328b00a2bb0222b90212b50202b30312b706e7bc00d10a01010506d99b29c46518197329b1070c196c29a2bd00c2bf00ebc402bc1a0d72c11f063e00b61101260f0052c300910900fa26000cc7289000c7146128a299a23298a252975622965e4295a27180638294a2129305c2920b229110829050c0c00060acbc402bc1a0d7c7028fa2928ea1f28da1d28ca1b28ba1928aa17289000cc7289,
0x104bc1b05d41104a41304946e181c710d70005c75ba2690592a00042111b120f22120d22020b21f20921e20721d74f21c8fc29b54a1b05a121b2bc00a7a51af2bf0275f61ae2b909e2b709d2bb09c7ca0257fa15a9a81ad7e209b7da0b71040102b529c2b328c2c101d10b2a046d1975711ac7750dd0b41f33c101621300296d21a40f04d40d04c40b04bc1b05d41104a41304997814810706746e181c710d764c07063404762c09361c00760f0052c300910900fa26000cc728900096b5c75ba2690592a00061b90db1b70b01b50af1b30ae1b10926ba1120020080050b18a61f150c1443690031bb00100701100910754b109bc500c2bc00a2bb0222b90212b70802b50202b30312c110a2bf06f7fb0dc7bc00d64c07060f0052c3009a26000cc728900097996c96b46c10b0b52a03017661590b41f340f04d40d04c40b04b41104a413049c710d70005b856226929f0150591ab05f11156f0e256b0742be00a2c101d05d0148ca1aa2bd1582bb0422b30862b90412b70292b508810b00dc1b02b5180c651419d7c91a97e103c7c50897bf03f7d90357bd05cbc50b671c0e17191a86c61576c214d46e18163302462b02e61b07361702661101260f0052c3009a26000cc72890003bf2091b510705a00529e2941b31a71b11566f91a56c915500800800503a6c01931b930051308576d04091a0525680511b52191b721871605020800420b2ff2072fe7142fd05a0150592fc8c32fb1bb00100701121300205d014211110bc5039000c1a5be56754b51b4173be3bb26720e20c0af05e0021981981b20061b11930006c01ba1b81b61b41932fa8ee21705a0150590b574110f20600421300205d01421115420b1a6209216000c1a5933b720e20c05e29d2f97ec0331040101070357d808863e00b62b02e10900fa26000cc72890002b510a29c1ff6f91a50081a435e0193672f83652f73632f63612f51b00061b31531b51521b91a31b715120600420f2f42092f321115020d0e020b1a2213002c1b02b3690031bb001000bc454b3be3b51ff2f23be0233bd2f13bb2f03b92ef3b72ee3b52ed0008fc54b3c029b2ec9292eb5cc2ea57709a7d10df46e181623099a26000cc728900097f4172bf1050af29a2e99302e857f2e75d42e67d92e546e18162b02ea26000cc72890009874172bf1050af2992e491a2e35690667c30725be14746e18161501ea26000cc72890009714172bf1050af2982e291f2e15c22e056d0987c709746e181619034a26000cc72890009754172bf1050af2972df9272de5ca2dd5750de7cf14f46e1816210c5a26000cc728900097d4172bf1050af29610e41602d91721541504f0ae01b0b10b40b50dd5bb0485c603b96d0b397805510401041307140f06540d06441108740b06356421410703f46e18141902c0b301ac710d761c00761101210900fa26000cc72890007bf7757692bf26710a2952dc7ec03310401010703f7be08663e00b61101210900fa26000cc72890002b310a28c04e3660198762133651a136321235f1a036119f6c905b1b60061b91056db19e52d14e7872db1b514d6c319d51519c76f2da1b31981b11936c103a51308576d2d900400800328e53c05a00914251a03226601826109625f09525d0947962115e910d5d82105c020f5be14726920e99b10c98a20d97220c9701965710da59310b58220b56a20a46c06f5681952be00a2650592630842c110a77419b0b401b0b12d80af1fe5f728c5c71f85b82913690031bb0012bd1092bb0222b90212b70802b50202b3031bc50ac7fb0dc7cb0817ed0b27dc1867c41087c21467bc00d54a1440070c046e18126b0170b301ac710d764c07063e00b62f03861c00761702661501e60f0052c3009a26000cc72890007a550c10b1fe01936704e36506236314c36114b35f19a87606189820900053d51b36800328e2d71b60061b91433660193630608732d636105686f2d5369003bc50ac0072d40091991b319836518835f1871b50836c103a87b2086cd14a6c505800052e51e5165121ba1b000528d2d35a12d29a82d146c06f2be00a2c12d02bb0222b90212b70802b50202b30317fb0dc7bc00d46e18164c07060f0052c3009a26000cc72890005f72bc10b28c0061b90db1b70b06ba,
0x17e103c7bf03f7d903596b0677bd05c46e181c710d763302462b02e62309961101260f0052c3009a26000cc728900026910705d00420f0e420b1142090e320715b71011305801505b1b321121656229f5b906805f09f21300205d01496b0670b41f341304941104a40f04d40d04c40b04bc1b05d46e181c710d760f005a26000cc728900026920c1071b30233b51ff3bf0e78be0c73bb0e63bd22c3b922b3b722a7110e420e0042091b320720e20b21b54a14450d036bc500c2bc00a2bf11605f09f56229f2c101d0b41f33c10162130022bb0422b30862b90412b70292b50885b906810b00d41304941104a40f04d40d04c40b04bc1b05d2112167e103c7bf03f7d903596b0677bd05c46e181c710d763302462b02e61101260f0052c3009a26000cc728900026920c10705b1b30e505f09f3be0230b41f33b51503b71543b91b23bb1103bd15c3c101641304941104a40f04d40d04c40b04bc1b05dc710d70002692112161b33bc0233bb2293b93043b72163b51ff54a1443bf0e750d036bc500c8be0c72bc00a56229f2c101d2bf0c93c10162bb0422b30862b90412b70292b50885b906810b00d05f07a5660e9c1b05d5701977e103c7c115e7bf03f7d903596b0677bd05c71e05e7140e87110e346e18163302462b02e6130c261101260f0052c3009a26000cc728900026920910705b1b30233bf0e73bd1b33bb22950d0368be0c72bc00a56229f2c101d2bf0743b51a23b91b63b71a63c10162bb0422b30862b90412b70292b50885b906810b00d05f1b556a118c1b05d7e103c7c50897bf03f7d903596b0677bd05c7180c871111446e18163302462b02e61702661101260f0052c3009a26000cc728900026920b10705b21b01936105636306036704e36506286f07987308a87606100200835f1a40090136c403d6bb09200503a1b00066c01931b31531b91a31b515251a01c1b71512112283690031bb0010070117ca0b93bf0e751702a51303750d036523227bc500c97903b8be0c72bc00a5c70dd56229f2c101d2bf0780b41f37741ac2bb0422b30862b90412b70292b50885b906810b00d5640a141304941104a40f04d40d04c40b04b5701977d32267c71177e103c7c315d7bf03f7d903596b0677bd05c7262257120a071115b46e181c710d763302462b02e62507761c00761903461501e61101260f0052c3009a26000cc728900026920710705b20e00420f0e420d1157100c78bf0e73be0233bb2a23bd2a32112a13b92243b72233b52228cd30320b07620905e20707571f1b405a0150592a050d0362bc00a2bf11656229f2bb0425bb0482b90412b70295b90687e103c96d0c17d903596b0677bd05c10621b2b529c2b328c2c101d10b21c46d1979781485c619b77520e05f09f0b41f33c101621300205d01441304941104a40f04d40d04c40b04bc1b05d46e181c710d763302462b02e61101260f0052c3009a26000cc72890005702691970061b90db1b70b01b50af1b30ae1b10926ba1120020080050b18a61f150c1443690031bb00100701100910754b109bc500c2bc00a2bb0222b90212b70802b50202b30312c110a2bf06f7fb0dc7bc00d64c07060f0052c3009a26000cc728900097946c10b0b521c22120e00420d22020b21f20921e20721d2111b174f21c05801505b3028fc29b5a121b54a1b02bc00a7a51af05f09f2bf0275f61ae2b909e2b709d2bb09c0b41f33c101621300205d0147ca0257fa15a9a81ad7e209b7da0b740f04d40d04c40b04bc1b05d41104a4130491040102b529c2b328c2c101d46e181c710d764c07063404762c09361c0072c300910900fa26000cc728900057026910a10621b00420f0e420d1152130027100c7c1b05d8bf1b30005633bd26921020a20820605b2a30b805f09f20c0040b41f320f0e621300240f04d40d04c40b04bc1b05d41104a413049c710d70003bb26921020a2082062a20e505f09f3be0230b41f33bd15c3bb1103c101640f04d40d04c40b04bc1b05d41104a4130493b92243b72233b5222c710d70008cc2692112a10233bf0e53bd15c3b51503b71543b91b23bb11021000420f0e420d11520b1142090e320715b71011356229f5b906896b2a005f09f0b41f33c101621300240f04d40d04c40b,
0x12bf2081050b405e05b0801b93bc0233b90ec20c0803c10168e31bb000c1a5935863be3ba3b63b420805e05b0802178ef31c74110f20600420b1b63b80233bd1b920f1223c10162130028e31bb73512121109f000c1a5935863be3ba3b63b420c20805e05b08000a2bb0422b90417e103c7d90352b529c2b328c2c101d46e18163302462b02e2c3009a26000cc72890002be2bc2b610a10704d23926601826523826323726123625f23525d23426904926b017c710d70007a454b04a01826723926523826323726123625f23525d2347a51fe54a14450d03126904926b017c710d70002be10b03104d5c71f82c000a5b82912b70802b30312bd04a2bb0222b90212b50207bc00d60f0052c3009a26000cc728900050d2be10b03111305801556214905f2337bc00d10a0101050b01070af05d014c1b00e7110e360f00510900fa26000cc72890003be2bf20905a0af31b3b80af3b71603b52328c51208cb1ab05801505f1ba3c101605d01456f0e256906656311674111f73423172415f71c0e17160507110e3c1b00e7c91a97c315d7bd05c61b07361501e60f005a26000cc72890003be2bf20910705a0af01505f07a0590b505d01457002759201fc1b00e74111f71e05e7ca0257ec03363e00b61c007a26000cc72890002bf20910505a0b031a3ba0233bd1b98d32308e322f57709a58711e7d11b77e103c10601010503310b00d7ed01f7bd1495930b556311363e00b63302462309960f00510900fa26000cc72890007407357257103c03be3b83b63b42bf0590af3191b80061b73181b31a71b11560006ee6c81ba1b40ae1503b40233b71543b91b23bb1103bd15c3c1016000c1a3be21109f0182611f725f1f525d1f45c71f826328a26528b5b82912bb0222b90212b50205d72925df2932b706e7bc00d2bd04a26904926b017c710d760f005a26000cc72890007c550d46426610b0b409204b5c83175be1475ba21a97a31697019696c3155723145681955642147cc22e7c21467be22d5e910d99b10c59310b46c06f5c71f82be00a5df2932bb0222b90212b70802b50202b30312bd04a7ed0b27bc00d10a0101051b897211d10708946e18163e00b61f0ad61702661501e61101260f0052c300910900fa26000cc72890007c55c150d2c02671b80b400904b0db1b80061b70b01b50af1b30ae1b10920006bb1ba05d0061b70b01b50af1b30ae1b10926ba08200400800904b1b928f0031fd5e93135c83125c03113671f25be2075ba31086904c3690031bb00100701176611cbc503926601826328a26528b25f1f52611f725d1f40b510a5d72925df2932bd04a7ed0b27cc22e7c41087c21467be22d26904926b017c710d763e00b61f0ad61702661501e611012a26000cc72890005c65b950d2c110b04d1fc36601936530f36330e36130d35f30c00086936804c30b51c30a6ca3097763080ae01b0b10d877418a51a1896c905b1b604b1b12900b301ac710d70005e85de5c95c65c15bf5bb2671b80b400904b0061b511b1b311a6ea14553d0c47971940b001b0af04b1bb001bc50390b301ac710d70005e85de5c15bf2671b81b61b00b400904b2046c01931b514d6c330751220551430676c20676e3051bb001bc50390005c15bf2671b81b60af00904b0061b90db1b70b01b50af1b30ae1b10926ba1120020080050b154b1098a61f10091077fb0dc3690031bb001007011bc500c64c070a26000cc728900050d2bd10b04a05d41304941104a40f04d40d04c40b04bc710d70002690490061b90db1b70b01b50af1b30ae1b10926ba1120020080050b18a61f150c1443690031bb00100701154b109009107bc500c2bc00a2bf0da2bb0222b90212b50202b30312c110a2b706e7fb0dc7cb0817bc00d10a01010505546511997903b5c70dd7741ac0b41f357019710705d46e18164c07061c00760f0052c300910900fa26000cc728900041241040e40c40a26905d0e78be0c756229f50d0362bc00a3be0232bf09a3bd0cb5760a28cc0ed05a0153bb0b805f09f3b90ec3b70eb3b50e03c101605d014c1b05d0590ea7240ca71f07b71111520c1b32c101d2bb0422b30862b90412b70292b50885b906810b00d0b41f341304941104a40f04d40d04c40b04b5701977d11b7,
0x11475931be9453325b90c34693314673300ae01b0b119410506d99b05746e1810b301ac710d763e00b63302462b02e2c300910900fa26000cc72890007977665e84170b40c31c92bc29146b1ca2bb0222b90212b50202b706e2be0317bc00d60f005a26000cc72890005b846846646446226610b0b415c2912bb0222b90212b50202bd1c92b706e7bc00d10a01010715446b32f99b05710505546511946e18161c00760f00510900fa26000cc72890009785e85b859253d1540130080086bb05d0050c700328e3690031bb00100701150d03652d04451702a53104351515852516551a01cbc500c2bc00a2bf01f2c101d7ec0cc2bb0422b30862b90412b70292b508810b00d99b0577ca0b97d51c87dd0ef7c71177e103c7c50897bf03f7d90357bd05c46e18163e00b63302462f03862b02e6270be61c00761903461702661101260f0052c3009a26000cc72890009785e859253d10715401826109625f09525d09426505926308426904926b017c710d700079777526615003b5c70289780b97750327cb01c51b28e0020080050c752d04451702a5310435151585251652bc00a2bf01f2bb0422b90412b70297ec0cc7d51c87dd0ef7c71177e103c7c50897d90351060102b529c2b328c2c101d10b1fe0090137a404a6bb05d54a1443690031bb00100701110506d50d11c53c05abc503946e18163e00b63302462f03862b02e6270be61c0076190346170262c300910900fa26000cc728900099a7977665922670af1470061b511b1b311a1b11060006eb1ba1b81b614600a2bf0272b909e2b709d2bb09c2bd03e7ca0257e209b7da0b77ec0331040101071122b529c2b328c2c101d10b1fe7a404a54a14453d0c47670d946e18163e00b63404762c09361c0072c300910900fa26000cc728900093d79658b57050c26711232e0b001b0af08b5e805799a0cc7ed03e2bc00a0b51595e11642bf0ee2bb0422b90412b70295b90689932487e51c77e103c7d903596b06746e1810b301ac710d763e00b6370bd63302462b02e60f0052c3009a26000cc728900093d79676658b53c2c02b42b210711210720d1c62091a871811100058256a21221005f10701826505926308426109625f09525d09477402879608b26904926b017c710d70005e95c72660af11001826316326112826516225f08c25d24777d1c576f24678b0bc76d0a47690b45cf0bb5c111d5dd1275bf05f5bb0489811c497314198f1c39711c296d0c126904946e18126b017c710d763302462507761702661501e611012a26000cc72890002661070b110a01936119f3651a11b60061b323e35f32d36732c36332b6df23d88b32a1b91056db19e8913290090131b12451b52446bb05d6dd2436e32423690031bb001000bc453453052e52c50c00510932820a00420f32720724173024071811100058256a21221020c20805f1073265a13257fa15a10401010705c7bc1165621ba74e1b171132454a14450d0dc00932386904c6bb05d3690031bb001007011bc50b605e0e53be09fc1b00e64c07060f00510900fa26000cc72890002bf21110a0e71120020080050820008686ba50d0080060dc23c73623f05801505f1ba71111400058956220b05c05a0db3221b60061bb001bc50ac1b323e1b91051b50831b103d6d31c10070696df23d6db19e6c505800053052c5245165143680050c722c3bc0233b922b3c1016000c1a3be3ba3b63b420f05e0b132120a00420732073431f8e331e21300220f0e620d0b8000c1a5873bb21020805e05b0b000800915500503a6c81566c01931b00061b91a300328e51308551a03253c05a1b51521b31531b71513690031bb001007011266018bc51f026505926312626109625f09525d09476d04077402878c12579608b0ae01b0b11c05bf05f5bb04897107296d0b391a0527c206691610e7be0785680515640a17160a37120a020600420b23c73623b8e531d20d0b83ba0804130ba41116140f12440d12340b1bf92223a9441be20f1222130025c603b5700275de1bd5881bc5e805759201f73512121109fc1b00e9780557ca0259901837e209b99a06d7ec03326904946e18126b0170b301ac710d763e00b63404761c00761501e611012a26000cc72890005864173be3b63b4,
0x100205d0142110e5000c1a59357105e05a19600421109f21300220d0f620f08d20b08f2090503bf25b2070a0c1b25a7230cf7310cd71b06b7170518c12597130a100058257456c56856450f3c005b19500420b1d520911f20710f20f16820d07b7400b571e0ea0005935712122100590c307c9750975c20bf7c602a7700a55160586c40831b41931b91431b71480090136bb05d6c103a50d11c1bb00151315426619451a01c00415abc500c2bc00a2b909e2b709d2bb09c2bf01f7ca0257e209b7da0b77ec0331040101070c02b529c2b328c2c101d10b06f0b001b46d10c0af08e99a10d5e80c394507d46e1810b301ac710d763e00b63404762c09361c0076190342c300910900fa26000cc72890007977665924170b40c006f2be03100046c10b06f2941b534e1b334d1b134c6f91a56f334b6f134a6ed34900800800328e53e34854234754434651a01c54a1b053c03e3690031bb0010070117ee3457f23447f43437ca0257fa15a7ec033bc500c64c07064634264425864034163e00b61c007a26000cc72890002bd10500415a34077933f5cb16d97d14f7ce25751e14a6cc1d41b00061b52561b31d36d31c16cf16c5251655212557d51d27d10df98216997e1345d016a5cc13377e25477a1321b714826201851a01c26515c7ca02510401010b1fe1b91437a404a00901354a14450d08286904c6bb05d3690031bb001bc500c26109625f09525d09426904946e18126b017c710d76270be6230996210c561c00710900fa26000cc72890007972bd2661060b100519410953505453104352f05352d04450d0827e51d17e11d07df1317dd16b86904c6bb05d99216498e12798c13098a12c3690031bb0015e00f55dc0bc5da0f45d80f1bc500c78e1cf78a1627881ce78612f46e1816370bd6330246310ce62f038a26000cc72890002bd2651050b100515c05f5be0a497107276c0857c203746e18161501ea26000cc72890005132bd2671050b115421387704e3660193651a136321236119f0090136bb05d3690031bb00135f1a06c905b000bc451b50c1b70051480e53be09f000c1a21105e0e533e21015173623f57002f58833d92212993a33c5c603b5de1bd9780b99902537cb01c7e333b78d33a2bc00a5331482bf15436314c36114b35f19a1b61467750328982096ea25251b28e1b91430020080581940090130050c705f15c6bb05d5252515732505830f352d14e5170a556b0f251519c5311cd56724f56510e3690031bb00177f16a92524e93512e7870f17710bf91d12d76f24678b0bc91924d9171c02c101d54a1440070c0213002bc50395d11695c924c5d912c5c307c2bb0425c111d5dd1275bd24b5bb0482b30862b90412b70292b508810b00d50d11c53c05ac1b03026610a98324a97b18498b1859751cc7e103c97314198f1c396f18296d0c17bf03f7d90357bd05c46e18163404763302462f03862b02e6270be61f0ad61c0076190346170266130c261101260f0052c3009a26000cc72890007977665924171070b10c00e53be09f2100042090e820b0c820d12b20f08d2070a07150e971911872112a7310cd7130a105a01521300205d014000c1abc459258257256a56656454b05e05819433921010771811100058256a51421205f15c0042090e820b0c820d12b20f08d2070a07150e971911872112a7310cd7130a105a01505915105f10757002f2110e7922129bc503958306a5730f056b0745670c956507810b00d5c603b21300205d01477503226610a7dd0ef7cd1cb7c50897c115e7bf03f7bd05c978147c1b00e46e18162f03861f0ad6170266130c261101260f005a26000cc728900059254b51a4172bf1b71070b115415120600420921820b33820f16820d07b3bf16771e0ea8cc166000bc457151a2122101b705915114336601936520336320236120035f201369003000bc41b90081433371b61461b91433660193653366e03353690031bb00188e249000bc46eb53336236035e00800314833492223a5c71485700277ca0b946e18161c007a26000cc72890009784172bf1070b114700a2bf01f2bd03e2bb0422b90412b70297ec0cc7e103c7d90351060102b529c2b328c2c101d10b15c53d15446333346511997903b5c7028775150267,
0x11936c70c66c103a5190465130377c90f97c30729760d197005f5c40f85be0a47720fa76c08c25e01825d24726317179719426111226515c7690b40b001b1b91430af1101b71480090135bb0485c603b51a01c5e805750d08296d0b300415a9780557ca02599a06d86904c6bb05d1040103690031bb00110703f10b0d8bc500c7be16f2bc04b26710526904946e18126b0170b301ac710d763e00b61c00761b07361501e61101210900fa26000cc728900057050f0b404b0061b306c1b50831b103d1b91436c70c66c50581b714800901351904651702a50d0827c90f97c709786904c6bb05d9760d197407c3690031bb00151a01c5c40f85c20bfbc500c00415a7ca0257721dd7700f746e18161c00761b073619034a26000cc72890002bd2611050b111201b0b10b40af0455bb0485c603b96d0b397805510401010703f92302f7be16f10b0d841602d2bc04b41504f7680d041108741307140f06540d06440b06346e18141902c0b301ac710d761c00761101210900fa26000cc728900057050f2670b41051c946b1ca2be031cc72890002bd10b0d80d80b001b0af1fb77418a78718b52d1fa51a1896da1056c91f91b804b0080dc50c11279705a53d1a55d82105c020f98a20d93c1dc86904c6bb05d41602d3690031bb00100701141504f41108741307140f06540d06440b063bc503926601826328a25d1f497220c26528b58a35458220b2611f725f1f55b82912c11f656a20a5df2935d72927e43537dc1865e910d5c71f899b10c2b706e59310b4651402bb0222b90212b50207ed0b22be03146c06f7c41087bc00d10a1a326904946e18141902c26b0170b301ac710d763e00b6370bd62f03861702660f005a26000cc728900057050f2bc0b404b2616eb2601b804b0080dc50c0d97660c059310b86904c6bb05d7ed0b22be0313690031bb00100701141602d10a0101051b841307140f06540d06441108740b063bc503941504f10708997211d7960c446e18141902cc710d763e00b61702610900fa26000cc72890007c55e85c153d2c02670b41a500420d13720f25f25c0182611b025f1b120b1d520911f20710f7400b559201f7ec0cc99b0575e91102671ac26505926308441702f4130ba4111617740289220450ae01b0b11a50580155c603b05b19505f1079780b93c101621300205d0145750de58306a56d09856b0745690665650782110e77cb027c1b00e2be04d2b70297cf1db7dd0ef7c71177c50897c315d7bf03f7d90351060101051a326904946e18126b0170b301ac710d763e00b62f03862b02e6210c561c00761903461702661501e61101210900fa26000cc728900057050f2bc10a0b41a335220c00420f351213002269049000c1a41625f21020a2082061b135020e00420d34f213002269049000c1a41626121020a2082061b002d40f06540d06440b06341504f41902cc710d70004164124102670b41ac0b45bb0487680d096d0c126610a46e181611012a26000cc728900050f1070b11a500a2b529c2b328c2c101d2bf0272b909e2b709d2bb09c10b0b27ca0257e209b7da0b77ec03346e18163e00b63404762c09361c0072c3009a26000cc72890005702bc1051a325b3be0b13b52328c12593bb0e620e00420d0f620b08f2090503b71602070a02130027230cf2110e571b06b7170518c51707130a1000c1a57456c56856450f05e05b1a100420d0f620f13620b08f2090502070a07230cf73313571b06b7170517130a105a1962110e505f19e58219756510e9172155751da92725e5cb16d97d14f7ce25758525d9371d95db13098d1317de0537881d852e2436dc24556d0a891f07f5c307c5bb04857002f97509796d0b39220457c602a7700a577825c7680d07be16f5c603b53c03e21300251605851e14a50e1d79780557ec033c1b03000415a6cc1d46c403d6bc1d646e18163e00b6310ce6210c561c007619034611012a26000cc72890005935684172bd2671b11050af19f00420b07620905e20707521116e20f0a720d07e71f07a7410a600059358357457156c53d21205f19e00420b07620905e20707521116e20f0a720d07e71f07a7410a605e19605b1953c1016213002000c1a59358257457156c56856453d50f1970150590c3213,
0x15dc0bc5ce1c55c40f85be0a47ca02578a26977c1e27720fa76c08c46e18163302462507761c00761b07361501ea26000cc72890002bf25f2121050b105b0b219f56905291b0405bf05f9710727c203776c08551203a1b00066c01931b51e01b31df6bc1de86b0b20ae01b0b10b48982685bb04896d0b36eb1465920c07670d97be16f1b91431b714800901350d08200415a7680d07960c453c03e51a01c2bc00a2bf04b2b529c2b328c2c101d86904c6bb05d10b0812b909e2b709d2bb09c41602d3690031bb0017ca0257e209b7da0b77ec03340f06541108741307141504f40d06440b063bc50390b506f46e18141902c0b301ac710d763e00b63404762c09361c00761501e6110122c3009a26000cc728900050f26710504b00420b07620905e20707520f0a720d07e71f07a7410a605e01505b1955831055650787bf0b396c0485ba0b456d0ae5750dd5690700b001b0af08b79705a53d04b0590c32110e757002710b0815e805759201f41602d3c101621300205d0147ca02599a06d7ec0337680d040f06541108741307141504f40d06440b063c1b00e0b506f46e18141902c0b301ac710d763e00b61c007611012a26000cc728900050f2bf26710504b12c98b16b5d812e7dc06a9340f346e18162f038a26000cc72890005834172bf1050b110505f9710725be1727c206691a05246e18161501ea26000cc72890005694172bf1050b107005f9710725be1727c206691a05256804b5650787bf0b396c0485ba0b456d0ae5750dd0b001b0af07059201f41602d7ec0337680d040f06541108741307141504f40d06440b063c1b00e0b506f46e18141902c0b301ac710d763e00b61501e611012a26000cc728900053d50f2bf26710504b16d5ca35d97d14f9261da7ce0de46e1816210c5a26000cc72890005754172bf1050b10dd07c5c21e197509791e0a87c609846e181619034a26000cc728900056d4172bf1050b10ae25c51e0ae77925e36314c36114b9261da57404b56d0a891f07f5690527700a591b04051605876c0856c403d51203a1b00066c01931b51e01b31df6bc1de86b0b28982686eb1461b714850d0dc0040081b914300907054035c79a35b5ec35a5650787bf29599e3595cb16d97d29600328e51a0325c307c5bf05f77402897529797129886904c6bb05d5c603b10b08159201f41602d3690031bb0010070119780557ca0257ec0337680d040f06541108741307141504f40d06440b063bc5039c1b00e0b506f46e18141902cc710d764235863e00b61c007a26000cc728900053d50f2bf2671050af07019a35e01936726736535736314c36114b00089986b3680b21a105a19605f19e58219757004b213002000c1a59357456c56856453d50f04b0061b51e01b31df6bc1de86b26736601936518835f1871b11d487b2086cd14a3690031bb001000bc451e50f3623601b81b60050ae0ae6ef3561b52666c915500054151b1ba0090701af7a404a54a14450d0dc0091425f61ae86904c6bb05d3690031bb001007011bc503926601826526326119125f18f25d18d9a81ad2631717972627750dd5c603b5e805797805599a06d10406f26904946e18126b017c710d764c07063e00b61c007a26000cc72890000b506f04b0b50b200057050f04b10510406f0005700b50b206710601096a06810b1fe5b81597a404a7670d954a14450d0dc86904c6bb05d3690031bb001007011009142bc503926606f46e18160f00510900fa26000cc72890001040b506f19226201826119025f18e25d18c2652657723557661595c50d15b906897726496b06710601010b06f26904946e18126b017c710d761b07360f00510900fa26000cc72890002661040b506f10d5e821199b10c79715059310b77419b7ed0b246c06f5c71f82b706e4651402bb0222b90212b50202be0312bd0d87bc00d46e18163e00b60f005a26000cc728900026610b0b506f0182670c426119125f18f25d18d53c03e2652632631717750dd2bc00a7972622b529c2b328c2c101d5c603b2bf0272b909e2b709d2bb09c5e805710b0b29780557ca0257e209b7da0b799a06d7ec03326904946e18126b017c710d763e00b63404762c09361c0072c3009a26000cc72890005701050b51051571b4,
0x17230cf73913a72112a7310cd05a01505f1070590c358b0ee5750de58306a5730f056b0745670c92110e757002759201f2be00a2bd03e2bb0422b90412b70297ec0cc7ca0b97e51c77cf1db7dd0ef7cd1cb7e103c7c50897c115e7d903521300205d0141060102b529c2b328c2c101d46e18163e00b6370bd63302462f03862b02e6210c561f0ad61c0076170266130c22c300910900fa26000cc7289000c1a99a97853c10a10414c1a01b60061b33711b11a41bb0011b9143000bc435f1b400814b37036201936136f35f36e369003000bc43663641b500814a36d5e336c79036b99536a2640182631632610f725f08c25d09077d10077107f76d0400ae01b5cf0bb5c307c5bf05f0b110a9811c49751cc9711c20b506f26904946e18126b0170b301ac710d763918062507761903461501ea26000cc728900093f92b91f91b26610714610900400850d0dc00328e86904c00910d6bb05d3690031bb001007011000bc453d53453052e52c51b1422661b40061b31a71b11561b92611b73696c91556eb26000053d51b1ba00910d3689213677732655191aa8cb36641402d41317b40f17a40d1792640182670d94110d540b0ff26313292b0fe77b1333be0235cf0bb5cd1343bd0cb9810fb97f0df25d1378cc0ed56f0e22610b325f0b27d20d27d009a4170dd3bb0b85700273b90ec3b70eb3b50e03c10167c90f921313c5780a95760a25740cf05f13d7ca025c1b00e9760d156910574007e7260d37240ca7220f671f07b7171780b506f26904946e18141902c26b017c710d762507762309961c00761b073a26000cc72890005c52bf20d1050b105b10c3655173648c836391f1e171b36241402d41317b40f17a40d1792640182670d94110d540b0ff26313292b0fe77b1333be0235cf0bb5cd1343bd0cb9810fb97f0df5c307c8cc0ed2610b325f0b27d20d27d009a3bb0b89750973b90ec3b70eb3b50e03c101657002721313c5780a95760a205f13d25d1377c6098c1b00e7ca02556910574007e7260d37240ca71f07b7171784170ae0b506f26904946e18141902c26b017c710d762507762309961c007619034a26000cc728900056d2bf20d1050b105b10b36151236091b1728c435f41402d41317b40f17a40d1792640182670d94110d540b0ff26313292b0fe77b1333be0235cf0bb5cd1343bd0cb3bb0b89810fb97f0df5bf05f8cc0ed05f0a62610b325f0b27d20d27d009a9710723b90ec3b70eb3b50e03c101657002759201f21313c5780a95760a225d1377c2066c1b00e7ca0257ec03374007e7260d37240ca71f07b7171784170700b506f26904946e18141902c26b017c710d763e00b62507762309961c00761501ea26000cc72890005692bf20d1050b105b10502d40f06541307141504f40d06440b0630b506f41902cc710d70004164102670d902d40f06541108741307141504f40d06440b06326601826326c25d1e54170f326512f7890f493512e7870f15db1305d912c98d13198b16b2610b325f0b27de13b7dc06a21313c5841355820cdc1b00e7400a773213673008d0b506f26904946e18141902c26b017c710d76310ce62f038a26000cc72890002bf20f1050b105b0d01c577c16326201826704f41402d41326b93735e4110d592b0fe5cf0bb9810fb7d20d25780a97262252651ce40f17725d09040d17640b1757890f491f1e176d0a491b1725db1305c307c5bf05f98d1319750979710722610b325f0b27de13b7c60987c206641707021300258413556c06b568051c1b00e73226a71a0fd7160a30b506f26904946e18141902c26b017c710d76310ce62507761903461501ea26000cc72890002bf2071050b105b0b400420f17420d1732090e120b08f2070fd73913a7290d471d0fc71b06b58b0ee57b13956f0e256d0987e51d17d51d27c90f97c70972110e79921649821699760d197407c10b0815e00f55d016a5c40f85c20bf7ca02578e1e477e1e37721dd7700f746e1816370bd6270be61c00761b073619034a26000cc72890002bf2612121050b105b0b300420f12220d0d320b1382090502070a37351217270a971d0fc71705158711e5790d256f0e25690667e11d07d30fb7c90f97c30722110e798e1279800bb9760d197005f10b081,
0x117b137269049000c1a41625d20d13701d46e181cc72890002c110a01d1cacc728900046b2bf140140cc72890004652bf0d704f0b506fc710d700041526704f071c710d7000413267071087c710d7000411267087065c710d700040f267065064c710d700040d267064063c710d700040b26706317b0b506fc710d700041326517a37ac710d700041126517917ac710d700040f265172179c710d700040d26516f379c710d700040f26316d378c710d700040d26316b377c710d700040d2610cc376644258a26000cc72890007f310b0000cc63e00ba26000cc728900099a7ec10700b06d63e00ba26000cc728900099a10506d03363e00ba26000cc72890007ec105033375639180a26000cc72890007e71071692486370bda26000cc72890009931070bd1c76370bda26000cc72890007e51071641d16370bda26000cc72890009937e510515e253634047a26000cc72890009907e2107047183634047a26000cc728900099010515d09b634047a26000cc72890007e210509b1c3633024a26000cc728900098f10702403c633024a26000cc72890007e110703c1d0633024a26000cc728900098f7e110515a3746310cea26000cc728900098d1070ce3736310cea26000cc72890007df1071311316310cea26000cc728900098d7df1050ef18562f038a26000cc728900098b1070380ef62f038a26000cc72890007dd1070b716b62f038a26000cc728900098b7dd1050930b762c093a26000cc72890007da10503503562b02ea26000cc72890007d910702e24a6270bea26000cc72890009831070be1c86270bea26000cc72890007d51071591d26270bea26000cc72890009837d51051561c4625077a26000cc7289000981107077226625077a26000cc72890007d31071550fb625077a26000cc72890009817d31050fb1b7623099a26000cc72890007d11070990df623099a26000cc728900097f7d11050df1db6210c5a26000cc72890007cf1070c518461f0ada26000cc728900097b1070ad1cb61f0ada26000cc72890007cd10708108161c007a26000cc72890007cb10b0070b961c007a26000cc72890009787ca1070b905561c007a26000cc728900097810505502561c007a26000cc72890007ca10502526461b073a26000cc72890009771070731a961b073a26000cc72890007c91071170f961b073a26000cc72890009777c91050f91cc619034a26000cc7289000975107034117619034a26000cc72890007c7107108097619034a26000cc72890009757c7105097108617026a26000cc72890007c410b026141617026a26000cc7289000973107141089617026a26000cc72890007c51070891b8617026a26000cc72890009737c51051501c261501ea26000cc728900097110701e15d61501ea26000cc72890007c31070c207261501ea26000cc72890009717c31050721826130c2a26000cc728900096f1070c115e6130c2a26000cc72890007c110703f0c1611012a26000cc728900096d10701203f611012a26000cc72890007bf10700d00d60f005a26000cc72890007bc10b00506760f005a26000cc728900096b10706705c60f005a26000cc72890007bd10705c05746e18100099b5e805716446e1810009925e114f1bd46e1810009915de13412746e18100098e5dd12713046e18100098c5db13012c46e18100098a5d912c37246e1810009865d511d16946e1810009825d10d10bb46e1810009805cf0bb13446e18100097e5cd07c24c46e18100097a5c906803b46e1810009795c603b0d146e1810009765c505f07c46e1810009745c304811d46e1810009725c102d05f46e1810009705bf02c24b46e18100096e5bd01b04846e18100096c5bb01806846e18100096a5b901702d41902cc710d700041641441241040e40c40a00a00a2c3009cc72890002c02be2bc2ba2b82b62b42b200901826904926b017c710d700026626426226025e25c01001010900fcc728900010a10610400f01b0b506f0b301ac710d70000b00ae01a04a7a51fe54a14450d0927c410810a14c99b0575e908ec1b02b94526f26704fbc51044651190b506f46e181c710d7617026a26000cc728900097853c4151040af14c0042090e820726e20b26d20d12b20f08d7150e9,
0x10651571b41936c70c66c103a1b714851904651303700400850d0dc1b91437c90f97c307200328e00910d86904c6bb05d97605f97002c53c03e51a01c3690031bb0010070115c40f85be0a47ec0337ca025bc500c7720fa76c08c0002bd25f1050b106406440c00a40f06541108741307141504f40b06300041626704f04941706e5700277ca0252110e7c1b00e0002bf10a1050b1049092263049000c1a5714162bf2101050b104900420b08f20d0f620905020f0d02070b471b06b7230cf71705121300205a06e56d0ae5750dd569070c1b0300004172bf2101050b106e0061b511b1b311a1b11061b72791b92786ea1456c01996e12770081190050c751538753d1425312768e31bb52f1ea8e138652d2758df3858c73845352748e738358711e7e115a58513b7df0ef58306a7dd09356b10f52538258b0ee7e515e99214f5e00f578e1cf98e1275dc0bc78a16298c1305da0f47881ce98a12c41400a5d80f141317a78612f2640102670d940b0ff92b0fe4111e892d2705cf0bb9810fb40d3815322738e423b5d10d19831567d41397d20d240f1e69212725c510c51717c8c91e956d10b5131038c517056910525d1373690031bb00151a167bc50b63be0233b90ec3b50e07373802610b325f0b23bd0cb3bb27157a0d45780a98cc0ed3b70eb7281737260d371f07b7191c620c00420b0922090d85700275881bc20f0d02070b43c10162130027ca0257e209b05a06ec1b00e0004162bf2622101050b109237f88e24936201936105686f07935f14b6c01931b514a36704e3650621b705b8760616c80910020083690031bb0010070111b9143000bc453351b51200800411937e51537d8c637c91d12d5c102d9731507c407400071856b4153bf2bf1050b105b10f23173512158711e7e115a98e1275dc0bc78a1622640102670d94110d592b0fe5cf0bb9810fb7d20d25780a972637b25d09076d0a45bf02c9710722610b325f0b27c2066213002568051c1b00e7160500004162bf2622091050b105b0d826d73913a58b0ee7e515e99214f5e00f578e1cf2640102670d94111e892d2705d10d19831567d413957a0d47281e725d1027710bf5c30489750972610b325f0b27c609821300256c06bc1b00e71a08f0004162bf26220b1050b105b09200420b07620905e20707520f0a720d07e71f07a7410a605e19657002759201f2130027ca0257ec033c1b00e0002bf21010505a06e19605f0a605b0a274007e7240ca20c06e57b1397d51569820d15d016a57709a7d10df97e07c5cc13320f04977e25477a13259201f7ec033000c1a5714162bf2632101050b104900420b07620905e20707571f07a05e19605b06e59201f2130027ec033000c1a57a5765712bf21020e20c1050b106e00420b1e720915f7290d47250a22070b400057a5762bf21221020e20c1050b105b06e04a7c402610a00f10710a0b001a0af14c46511997902026704f00053c41510402004a7a51fe54a14450d0920007c546426610b04a0042070a020b1e720915f7130a17290d47250a205a0150590b520f0a720d07e7410224171be57b1397d515994526f05f10759201f57709a58306a56b0745650782110e72be04d2bd03e7ec00b99b0572650592630845e91107740280ae01a2b70290b110a7d10997dd0b77c50897bf00d7d902e10600f10b02021300205d014c1b02bbc510426704f5c603b00097953c41510402002220911f00074141641526426221002200420d13720f17b25c0102611b025f1b1c1b02b21313c20b1d520710f26704fbc510400074141641526426221020802200420d12b20f08d20b07620905e20707572112a7310cd71f1b400058257257021221005b0211f82bb0222b90212b50202b706e2bd0d84650d75c603b2be0317bc00500097910b02001025f0fa2610f725d10277310177107f9201e691e1770005c45c240f2662642620af18101025f08c25d09076d0402610cc91a1760005be40d2662642620af0c00c00b506f00079776659241706f0800b506f0005864173be3b63b42bf20810505e05b0800920b506f0007c550d46426610b0921f00b506f000bc541241040e40c40a26426226025e25c18026c269049000c1a41626320f04925f269049000c1a41625d20f,
0x151a03241604f40f12440d12340b1bf26109625f09525d09426611094408e79608b5e805799a06d4130ba2650599220457740285c603b97805526312641117e78c12593a17d5de13499015d7e209b7da0350ae01a0b10252c101d00010a1050251e956d0a891f07f41604f8c817c7700a50005c25173bf2670af05b04b0805870b02090e87150e956719820f0e620d0b83b51ff3ba03954a1443b704b50d0dc00328e86904c00910d6bb05d05a0155bf02c3690031bb0010070110590c305f04997129857002fbc518059207d40f12440d12341604f40b06353c05a26109625f09525d09451a0322650594130ba26312641117e94408e26611079608b77402892204578c12593a17d5e80575c603b5de13421109f21300205d01499a06d97805599015dc1b00e0003be2bf1050af03929d20f22a20d0eb000c1a5933b705e04b0ed71f07b20c0042092198cd0cb3bc0233b927f20b08f8c91e971b06b56d0a891f07f7700a55160586c40831b40392070641b11d66bd1d75cd07c5d511d20f0b150f04b97f29a9872993b51ff1b714854a14400400850d0dc1b914305a01500328e86904c00910d6bb05d5bf02c0590c35c30483690031bb00100701105f04997129857002f975297bc518059207d40f12440d12341604f40b06353c05a26109625f09525d09451a0322650594130ba26312641117e94408e26611079608b77402892204578c12593a17d5e80575c603b5de13421109f3c101621300205d01499a06d97805599015dc1b00e0003be3ba3b62bf1050af03938e72d38d20a00420d0ca57f38c7250a293138b57727e78238a92927d52838977a27c6d638852016c6ce1d320905071705156905291b04076c08551203a6c01931b20061bb001bc5039213002c1b03041604f0005d45cc5be26721020e2061b81b61b41b00af05b0050391521b40061b31531bb001000bc43be2102071b81b61b00640b13bb0e620e00420d0ca7250a257727e92927d5cd07c97f0df20b13871d0fc56f13e9211015c505f9770f93b51ff3bf1033b71602090502070a38c517071705156905291b0405bf02c9710727d025577a27c7c80467721eb7c203776c08552016c5180c651203a6ce1d36c606c6c01931b20061b503305a0151b11d60590c36bd1d71b714854a1442110e500400850d0dc1b914305f04957002f00328e00910d59207d50f04b41604f53c05a51a03294408e26611079608b77402892204521300205d01486904c6bb05d5e80575c603bc1b02b3690031bb00100701199a06d978055bc500c0002bd1050af03316e21000420d07e20b07620905e20707520f0a771f07a7410a600059357153d21205f04900420b07620905e20707521116e20f0a720d07e71f07a7410a605e19605b03357b27b92d1ee5d10d198315656b0f291d13f5c102d97315058b1dc93d1ed5e114f99315e7d416577e2517c415876e19c78e1ec7e40545342425241c151419d56d0a891f07f5c30489750976e22446d225656f13e9211015c505f9770f97c80467721eb5180c66c61576c214d7c602a7700a551605800400857002f00328e00910d59207d41604f53c05a51a03294408e26611079608b7740289220453c10162130025e80575c603bc1b02b3690031bb00100701199a06d978055bc500c6c40830002bd1b51050af0330042110e5213002c1b25a20f17420d1732070fd05f27a20b1382090e173913a7290d471b06b71d0fc00058a57a56e56c56a5153c005b03317179719426201026111226515c25f06425d06510710a26706e00400800328e00910d53c03e7ec03351a01c7ca0253690031bb001007011bc500c2bc0092bf0492b909e2b709d2bb09c7e209b7da0352b529c2b328c2c101d00010a1050b10250489750975c20bf7c602a7700a55160586c40831b41936c103a5131541b714800400850d0dc1b914300328e00910d86904c6bb05d53c03e51a01c3690031bb0010070117ec0337ca025bc50390002bd2671050b106e0831b41936c50586c103a1b714851702a51303700400850d0dc1b91437c70977c307200328e00910d86904c6bb05d97404897002c53c03e51a01c3690031bb0010070115c20bf5be0a47ec0337ca025bc500c77010276c0900002bd25d1050b1,
0x100a4110d592b10077c1e225e0390020081b914300706900510940d0470090135cf0bb53505452d04452f05351904651702a5310435bf02c51303750d0366bb05d40f04940b04b9810777e51647dd0b77df1317c91177c71087e103c97101e7c30c27bd05c3690031bb00126704f000bc44164142bd1070af03928293f14692a0ff91e28191a17500040b26610704b17226401026316d25f0fa7731019201e625d10277107f91e17726112876f13f91c3975c505f5c30485c102d97707397503497314100040f2661070af04916f26401026316b2610cc25f08c25d09076d04091a1760005be40d2660af0470061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a01c7ca0b997903b5c702877508426201025d0392650492610470020081b91430090130070690051096bb05d53505452d04452f05351904651702a53104351303750d0363690031bb00126704f7e51647dd0b77df1317c91177c71087e103c7c30c27bd05c000bc441641440e40c40a2bd25e1070af03917a41200a41117900041641440e40c40a2650491e841000a41339692d1ee93d1ed5d10d15e114f9830be9930bd78e1e477e1e300041641440e40c40a2611070af04726b41200a4110d540f17740d17640b17592b1009371d991f07f91b0405cf0bb5db1305c30485bf02c98107798d0ce97503497101e7881e577c28377010276c09000041641425d1070af03914693e28292a0ff91e28191a17540a00a40d0c040f1814150227400b559201f7ec00b99b0575e911026704f41702f4130ba4111612650592630849220457740285c603b9780b97cb02757101105801505b03358306a5730f05c505f5c304856b0745bf02c5670c956507821300205d0142110e57dd0b77cd0819770739750347c508997101e7c103f7bf00dc1b00e0003bf2bf1070af05e0352791b60061b92781b511b1b311a1b11066ea1456c01996e12770081195131030050355322738c512071603a20b0db8e43955881bc7e20479911345df03941502053d01126109625f09525d09457709a40f12440d12340b1bf79608b51a1671bb001bc50b67d109956311658b0ee58711e56f0e241707d94408e5e805799a00b7ed01f05b0335930c31050255750de58306a5730f058513b56d09856b0745690665670c956507821300205d01420f16820d07b10b0077e51647cf0c57dd0b77cd0817df1317c91177c71087e103c7c50897c30c27c103f7bf00d7bd05cc1b00e71e0ea7ca0da8cc1660005713bf2bf2101070af0590110042090502070a300071621221020e20c20a03a12626201026517a41200a41117e78c12593a17d26704f0005df41641440e40c40a26025e25c0af0390831b40061b306c6c70c61b103d6c50585191aa51717c8cb1ab1b714850d0dc86904c8c91ef71c13871a08f20a03500400800701100328e1b914300910d6bb05d51a1673690031bb00120d07b8cc166bc50b671e0ea00058a58658458257657457156e56c56a56856453d3bf21010705a05901127453410953127652f1ea52d2758e73948e322f8e12808df39373817473412273213673008d20e00420703520903950d08221300286904c6bb05dc1b02b3690031bb001bc50b600058a58658458257657456c5685643bf21020c20a10705a05900503516c5213926ce3918d32301b61936c103a1b529e72415f1b914300901350d08286904c6bb05d5131033690031bb0018c5120bc50b67160500005765683bf20910705a0590050393908d138f51e28d52f1ea8e128073226a72226e1b103d6c505851717c5131031bb0018c91ef8c5120bc50b671a0fd7160a300058457456c5685643bf2070590050350a02060042090e820d12b7130a17150e972112a20f08d7310cd20b0c871911800058257256a56656421221005b03317056905291b0408c410376c08551203a6c01931b50836c505851704b5c30489752973be0395bf02c97129805a01505f0491b714800400850d0dc1b914300328e86904c00910d6bb05d3690031bb001007011bc51800590c32110e72be0092b909e2b709d2bb09c2bd0332b529c2b328c21300205d01459207d57002fc1b03053c05a,
0x11dc71d0fc2070fd71b06b7191185d10d193d1ed56f13e92110156d0a891f07f56b0f291d13f9830be78e1e477e1e37721dd7700f776e1282130025e114f5c505f5c30485c102dc1b0309930bd9770739750349731410004172612101070af05b0510102630847740285c603b97806d000c1a40a2bd26626426025e25c10a0af0100d320c00420f1227270a97351212070a357917f92b1005873a27170515cf0bb9393a120b13856905291b04098107778a26977c1e22090e171d0fc56f13e9211017720fa76c08c2130025c505f5dd1275bf02cc1b03097707398f02497101e00041725f2101070af05b04013558525d7321369371d920e00420b08f2090507881e520d0d37270a957917f92b10077c28371b06b56d0a891f07f7701022070a371705156905291b04076c0902130025cf0bb5db1305c30485bf02cc1b03098107798d0ce97503497101e00041725d2101070af05b0500061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a0327740285c603b97806d26512f2610f77713a078718b40b0630020081b91430090130070690051096bb05d53505452d04452f05351904651702a53104351303750d03610b0053690031bb0017e51647dd0b77df1317c91177c71087e103c7c30c27bd05cbc500c000c1a2bd2671070af0630102670322650597740285c603b9780b97cb01c51b14253c03e7ec00b99b0575e908e94507d5930a62631637400a777d10092a17f57828572739f25f08c25d09076d04091a05256813d71739e20e00420d39d20939c20739b73024020b0c87191b558306e26112876f13f0ae01a0b112d91c0f256a06553505452d04452f053531043bc500c2bc04d5cf0bb5c102d5bf02c2b70299810777e51647dd0b77df1317e103c97314197101e7d902e2bf06410600f213002105025c1b03010b05800041721005f0650061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a03226601025f08c25d09076d04091a05256813d71717820c00420905e20707571f07a20f08d26308457002f7740289220455c603b97806d26512f78739a40b3997312840020081b91430090132611286bb05d76f13f0070690051093690031bb0010ae01a53505452d04452f05351904651702a53104351303750d036bc500c0b112d2bc04d5d912c5c102d5bf02c2b70297e51647dd0b798b0387df1317c91177c71087e103c97314197101e7c30c27d902e7bd05c10600f20b0c82bf06410502591c0f27191b521300210b05856a065c1b0309340f300058341721005f06e0061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c80918760610020081b914300706900510900901351a01c53505452d04452f05351904651702a53104351303750d0367ca0b97e51647dd0b77df1317c91177c71087e103c7c30c27bd05c6bb05d10600f3690031bb001105025bc500c000c1a97840a2bd26426010a0af06d0061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a01c7ca0b997903b5c704592302f57107a71e07620a00420d1c62091a82072417181110ae01a0b112e20f08d9340f37312845821070020081b91430090136bb05d0070690051093690031bb00153505452d04452f05351904651702a53104351303750d036bc500c2bc04d5d912c2b70297e51647dd0b798b0387df1317c91177c71087e103c7c30c27d902e7bd05c10600f2bf06410502521300210b058c1b03000056a41721005f06510758306a56b0747dd0b77c508910600f10502510b0580002bf21221005f0642332be03100010b05f05827a71d39805e0e5000c1a56e5183bf2110550f67230cf20c00420f13620b08f2090502070a373313571b06b71705100058457456c56856621221005b04c0061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a01c7ca0b997903b5c70459230ba412,
0x10e72be04d2bd039213002c1b02b2b70d60ae01a7c50890b110a10600d10b00126704f417000000bc44140030d746404a2be0317c402626704f41700000010b0010e420e00420d11520b1142090e320715b7101135621497bc005213002c1b00e2be03110a00d10700105800021100700041700007d5930c394428857002f5e805799a00b7ed03e79705a92212953d00f7750325c603b9780b97cb01c51b0030020080090136bb05d1bb00100510900706951904651702a51303750d03626610a0b001a0af009213002c1b02bbc500c53505453104352f05352d0442bc04d2bf0067c91177bd05c10b0262b70d60580002110077e51647dd0b77df1317c71087e103c7c50897c30c20004171070010575e928899a00b94507d7ed01f5930c357002f92212977503251b0030020080051095351ec52d14e52f1d85191eb5170a55311cd00901350d11c78f0f57870f17890f47730f87710bf78b0bc7672865130855e114f5d912c5db1305c505f5c30485dd1275b901776d0a46bb05d1bb001bc50ac79705a00728753d00f5c603b9781479930bd98b03898d0ce97707397503498f02496b06726610a5bf02c0b001a21300297101e0af009058000211007c1b00e0004172bf1070060061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650623690031b91436c80918760611bb001000bc451b51851651200800300306f7960c45930c357002f92212977503221300251b142c1b02bbc50ac0070695351ec52d14e52f1d85311cd78f0f57870f17890f478b0bc76728626610a5e114f5d912c5db1305dd1275b90170b001a9930bd98b03898d0ce98f02496b0670af0090580002110070005c753d41710700f0061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c80918760610020081b91430090136bb05d0070690051093690031bb00151a01c53505453104352f05352d044bc500c51904651702a51303750d0362bc04d2bf0277ca0b997903b5c704592302f5710c3592009213002c1b0302b70d610b0057e51647dd0b77df1317c91177c71087e103c7c50897c30c27bd05c0580002110070004171070af00911b1b40061b311a1b11061b71516ea25257002f9220455c603b0020081b91439780b90090137cb01c6bb05d51b1420070690051091bb00153c03e53505453104352f05352d044bc500c50d0362bc04d2bf01f7ec00b99b0575e908e2130022b70d610b005c1b0300580002110077e51647dd0b77df1317e103c7c50897bd05c94507d0005924171070af00914626706393e3ad92a17f0ae01a0b127291e0a891a05258c3ac57828592013e56c3ab56813d73b3aa72722856e05571b3a97173a85373a75232277e71697d315551904651702a5130372bc04d5c505f2b70d69770737c91177c71087c50897c30c22bf0e710600d10b05805e0e53be09fc1b0300004172110073a620e00420d3a520b07620905e2070757473a471f1b45993a35710da7cb0077f30002be03110a00d10700905a01505f06521300205d014c1b03000041721005800000f10502500010a10600d03358306a5730f056b0745670c95650782be0092bd0102c101d0ae01a2130022bb0422b30862b90412b70292b508810b0050b1012c1b0307dd0b77cd0817e103c7c50897c103f7bf00d7d902e7bd05c00041721010705b00925057203356b0f256724f56510e92524e91d12d91924d9171c05c90685c102d5bd01b5bb0185830f397b0ad97314196f0c196d01293512e5d912c21300298b038c1b0300004172101070b105b0120061b306c1b103d6c70ab6c508a8740aa87206036201936105686f07935f14b6c01931b514a1b705b36704e3650626c809187606151a01c7ca0b997903b5c702877505926401025f04025d0502610510020081b914300901340b04b0070690051096bb05d26706353505452d04452f05351904651702a53104351303750d03610b0053690031bb001c1b0307e51647dd0b77df1317c91177c71087e103c7c30c27bd05cbc500c0004172bd2101070af05b0101737290d420c00420f17457b27b73913a2090e120b0c892d1ee58b,
0x10b505801574102205b02105f0642110e759201f58306a5730f05710da2be04d21300205d0142bd3b1c1b02b51a3b0bc51047ec00b41400a99b0574130ba4111612650592630845e91109220457740285c603b9780b97cb00340d04740f0492b70d65bf02c0ae01a7dd0b77cd0817c508997101e0b110a40b04b10600d10b00126704f417000000000142bc500c53505453104352f05352d04451a01c2bc00453c0037e51647dd0b77df1317e103c10600d10b0010007cb00327f3b80238c91ef3b71603b53af71a0fd8c512020600471603a20b0053bd0cb3bb27120f16820d07b8cc16671e0ea2090af3c10163bf01105801505b04c05f06421300205d014c1b00e58513b5750de57002756d0985690665670c92110e72be04d2b70d60ae01a7cf0c57df1317c71087c50897c30c20b110a7c103f10600d10b00126704f4170000007cb2bc0041b63b80233b71a63b51a23c1016000c1a3be3bc3ba20b05e005003bc50ac41502000728710502510b00100053c0033ae3bf03546b14005f064211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4287135872 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4287135872) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4287135872 12 c_Sw_m5s4_4287135872 (by decide +kernel)

theorem lb_m5s4_4287135872 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4287135872 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4287135872 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4287135872

def f_2 (x : Fin 5 → Bool) : Bool := (4034953344 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4034953344

def f_3 (x : Fin 5 → Bool) : Bool := (4286611584 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4286611584

def f_1 (x : Fin 6 → Bool) : Bool := (18422748335166242816 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4287135872 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4287135872

def f_4 (x : Fin 6 → Bool) : Bool := (18422748884922056704 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (340281328472461233323763877639331250176 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (39 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98401__k8

theorem PEqualNP.Outside.V_meta_98401__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281328472461233323763877639331250176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281328472461233323763877639331250176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98401__k8.upper, PEqualNP.Outside.V_meta_98401__k8.lower_0⟩
