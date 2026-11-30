import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101152__k8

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

def f_m5s3_4293979872 (x : Fin 5 → Bool) : Bool := (4293979872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293979872 : List ℕ := [0x100002612f00000000000540f87b00000000000000000000000000000000000000000000000000000000000000000000000000000000093d88dc6d2b29800009b4d6693399000000000000000000000000000000000000000000000000000000000000000000000000002c800000000000000000000000000000000000000000000000000000000000000000002e0000000000000000002ca00003940000b08000000000028800005b400000000000000000000000000000000000000000000000be9e000000000000000000001e00077800000000000000000000000000000000000000000000001940000000000031ba00147000000000b600000000000000970000000000051800000000000000000000000000000000000178c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c80000e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d800000000000000000000000000000000000000002380120000023c000000002be000000000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000008e468000000000000000000000000000023600000bc00006d0000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000001b2008d000001d6c35c00d6000000000430000000000000000000012a00000000000000000000a600000000000000000000000000000000004600001140f8ac30170b05428008f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e270791e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a0000000000000000000000001d600001e0000000000000000002b40000002ae000000000000000000000000000000000000000000000000000000000000000000050400ea61000000000000000000000000000002d400609d0ba000000000009580000000000000000000000000000000000000000000000000ac00000ec0032800ee8739970e40000000000041800000000000000000001bc000000000000000000000000000000000000000000154a9541bd4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017100000000000000000000000000000000000000000000000000000000000000000001720000000000000000000000000000000000000000000000000002de0000000000000000000000000000000000000000000009e00000000000000000000001dc0049001da000000000000000000000000000000000000000000000000020472004a5167650000000000670026e00000000000aa80000000000000000000000000000126db602086aa50e0d01a2402830120e,
0x1000000000000000000000000000000000000000000000000000000000000000004b80000000029a000000000000000000000000000000012c000000000000000002b60000000000000002d1580000000000000000000000000000000000000000000000000000000000000000000001420000134620000000000000000000000000006a800012d004780000198000000000000000004a8000000000000000000000000000000000000000000000012c0000000003a94400003d0023a00a789800000000000840000000000000000007080000000000000000000000000000000000000000000000000457f2ca52000044a26000000000bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e80000000000000000000000000000000000000000720000000000000000005800000000000000005ba86000000000000000000000000000000000000000000000000000000000000000000000000005f8009c9d0000000000000000000000000000000000000000000ec4880000000000000000000000000000000000000000000000000000000000004000000cd000000000294e8000065800000032108013800002d6cc0000000000000000e3005580000000000000a400000000000000000000000000000000204f800000000000c0000031c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000009800000000000000000000ae0000000000000000000013800000021c00000000000000000000000000000000000000000000000000000000000000000000000000000006200000000109000000000000000000000000000000000022000000000000000000003140000000020e0000000000000000000000000000000000000000000000000000004f0000000000000206000004c000086c200105000010a00000000000830000000700000000000000104810000000000000000000000000000000000000000000000005cb45b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000588000000000000000000000000000000000000000000000000000000000000000000000000000000930000000002ae5000000000000000000000000000000000000000000000000000000000b300000000000000000000000000000000000000000000000000000000000000000000004c8000000000000000000000000000000000000000000988000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320015300000000000000000000000000000000000000000000000000000000000013d00550000000000000000000000000000000000000000000000000000000000000002a20000000000000000000000000000000000000000000000000000000000002a4000000000000000000000000000000000000000000000000000000000000230670000000b50000000000000001219148e49250000000009c9361e000000000000000000002bc4222a351285409800000000000000000000000000000000000000000000000000000000000003d2c164b45b25351a6d268b4001409fcf80000002c15eae000000000000000000000c9baf10010db96913adc7e7d3f42e150c0180000fa1e290160a00001f21b1182000007e03c081200001fa010017c00000000000000000000000000000000000000000000000000000000000000000001280000000000000000000000000000000000000000000000000000000000000000058000000000000000000000000042000000001590000000001480000000000000000000000000000000000000000000004400000000000000000000000004000000000000003480000000000000000000000000000000000006800000000000f80380000f77b0009200003d4900000000014900001e88a00001e602803fe02bd0000000000000188c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045400007300000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053800000033c80000000000000000000000000000002f0edd20000000000000000015e00000000000000d853b3800000000000000000000000000000000000000000000000000000000000000000000000000aa3a2080000000000000000000000008b80000960000000381b80000000000000003580000000000000000000000000000000000000000000000000e200000005416c5800003300000000c8a0000000000d54b6480000000000000686fd7400000000000000052800000000000000000116000000000067d800887f3080001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022400005980238000026c0000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293979872 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293979872

def c_Sw_m5s3_4293979872 : List ℕ := [0x101d5f30c860304074208475203044e08345e06115b0c70580082ad00e15d0030070113010a10570323fc01c3fe02f40602e41a0353f202a93300244702d4840c64300c545a0214580c445204e45001220400c73b0607780c36280c261203f74e0375fe03674c06a7460535f602c7440185f40272070a02030172010161ff0151fd0141fb0135ae0c15ab0c059e08235609f05b00798703b4d805e4c202b4b30104ae00f4ac0684a60194a40064a304849b00120900a7f00009db0f20005eb1b01ab0ab05c0f30041570bf15508115303454205f15d0033f202a93300220400c00200d0070be2070a02030172010161ff0151fd0141fb01300504d20900a9db0f20006ab5eb40a15a1580080f613b2a60332a90bd0006aa2ac2aa2a42a20f513a54d13915600415513815304c0003fd2a42a215c15a1580090f400415508015304c54f07f0080f315702615d00393300220400c2070a02030172010161ff0151fd0141fb01320900a9db0f20005eb3ff2a52a215a1580f300b0b10bc0ab03f6280bb6130354300ba41b0b900400d00305f56b0b85430341520046d00a415503e1570262ad00e15d0030070113f202a93300220400c6bb0b70ad07e2070a02030172010161ff0151fd0141fb0134d805e4c202b49b00120900a0af0097f00009db0f20005eb2a515a1580080f313754b13600807d15200415d0031570b615507c0009323fa2a315a1580aa1352aa0332a91342a71332a51322a31310006d02ac0a40b53540b43f202a20400c2070a02030172010161ff0151fd0141fb0135ea0050b000b0ab03d76d02973b0b34790b24470b17190b06e70552fa01b0ad05d2ff07b2fd07a75e04b6f007946a04a0580080570252f90af2f70ae5c90785ba0775a105b59706e35609f30301a05b00798703b4cc0244bf02049b00120900a0af0097f00009db0f20004594513001a905c0a30aa2f801b2fb1302ff12f2fd12e70e12d6fa12c6f212b0580080570322f70ad5bf0ac5ab05c5a307530301a05b00798703b00046f45b4533001a705c0a212a5a81291aa0231af0761a905b1ad0ab1a70755a00255a207405600805d0a20591282f71271b10a12ff06d2fd06c2fb0556e61262f90aa70e1251b302205b00798703b00048545945345144643141b4073ff3f33010a11241a60231a91231ab1221ad1211af1201b302298703b0002fe2fc2fa2f82f61b005d0a211f5d411e05c03c98703b0004854313011b10a101b30103c2f70492f905a2fb0592fd0582ff0571b00231a90735ab11d1ab0721a70715a111c1af0701ad06f5c911b45b11a4511194791180580080570a005d1175ff1165f511561d1144461130b005635609f30301a1b302205b00798703b4cc0244ae00f4a40067f00009db0f20005eb2070a001b2f704930103c1b00231af0a91ad0a81ab0a71a906e1a70a65961122ff06d2fd06c2fb0552f90a56e611130301a1b302298703b00044705c0570a00a434b09f34d0a034f0a13510a235311035510f20610e98703b3590a39db0f200035609f00c2030172010161ff0151fd0141fb0135ea0050b000b0ad06b75a10d0ab01874510c3520a435510b3510f634f0f534d0f434b0f335710a20710920500293203b4bb0284a400649b0013590a320900a0af0097f00009db0f200098703b00c2030172010161ff0151fd0141fb0135ea0050b000b0ad0547521080ab01874510720500293203b2070a24b30104a400649b00120900a0af0097f00009db0f20009873510f600c2030172010161ff0151fd0141fb0135ea0050b000b0ab06a74d1060ad06974210520500293203b2070a14ac0684a304849b00120900a0af0097f00009db0f200098734f0f500c2030172010161ff0151fd0141fb0135ea0050b000b0ab0187451040ad06774010320500293203b2070a04a40064a104749b00120900a0af0097f00009db0f200098734d0f400c2030172010161ff0151fd0141fb0135ea0050b000b0ab0537471020ad06774010120500293203b20709f4a60194a104749b00120900a0af0097f00009db0f200098734b0f31007ef0ff7ed0fe4460fd3f209e0060fc05a0fb7f100149a0fa93203b9860f90ae0f87f30f77eb0f67e90f57e70f47e50f37e30f20009db0f2,
0x102c5f40274ae00f4a60194a400620900a7f00009db0f20002062040ab07503415200454205f15503e00200d3f202a0090665ea0050b000b0ad0750ab02c5f702f3ff04c15d00300701115b0311590421570264a601949b0010af0097f00009db0f20009322a52a220500404c00415508115303454201f0080753f90945f10de3f301e5eb07e15d00315b0311590421570264a104749b0017f00009db0f20009322a52a22050ad00407515554815400200d15200415d00300701115b03115904215702669809615503e0009323f82a500800407503854e05115200400200d15503e00904c15d00300701115b0311590421570260009323ff2a52a200404c0e42a40576b70e300041641240a2ac2a200506e0b956b0b86bb0b700400d00305154f03815200415503e00904c1570262a405a2ad00e15d00300701100093241b41240a4073ff3fd3f22a215a15805a08015400415304c54f07f0003ff2a215c15a15815600904c0966990e22a405700400d00305100904c54f03815200415915315b15215515115715030114f6f014e4500127440655f501c3fd09e41a03561214d2a306e76308746f14c3f714b3fb0855f314a3fe02f40602e5f60e15fe09574704e74f02145307445b0320560080590e044d0df7410675ef1495bf0ac5a30752ad00e15d0030070113f90943f301e40b01d41304593300220400c05d04459704920705620308f1fd08e20108d1ff08c1fb08b44702d1b103c0b100560b05260f03a6030395f10de5ed08a73b0435ab05c59c0dd35609f05b00798703b4c202b4bf0204bb0284b30104ae00f4a60194a40064a30484a104749f14849d08949b00120900a7f00009db0f20005ea1a70ad06700415508015304c54f07f00800d00514700306369d14669614515b0311590421570262a405a2ad00e15d00300701100093241b41240a4073ff3fd3f63f22a209e0aa15b0dc1590db0009323fa2a306e00d00304100901f54d09354309215a0580070be15905900505700041b41240a4073ff3fd3f22ac2a42a215c05a09e00600d00304154d14400901f5430da0003fd3f215900405900415709115504f15303855609054c04154e05100200d0090f400041b4073ff3fd2a42a215c15a1580060040581436b31422aa0f56ab04d00041240a2ac2a42a20050570a91ae0231ad0a81ab0a71a906e1a70a61b302298703b0005971b00491415af14005c03c30001b2f70492f905a2fb0592fd0582ff05740b01d20400c45f03020308f1fd08e20108d1ff08c1fb08b75305460f03a6030395ed08a0ac00b0ab0a12070560b100535609f30301a98703b4bf0204b301049d08949b00120900a0af0097f00009db0f20005ea1b103c0645a10503fc01c05c03c20400c30001b1ff0d91fb0d84500122030d72010d61fd0d52f70492f905a2fb0592fd0582ff0575fe0365f602c7440185f402735609f30301a98703b4ae00f4a60194a400620900a7f00009db0f20002061b10ab0a103c05d05030001b5a00642f70492f905a2fb0592fd0582ff0574500123fc01c1b00687440185f40270aa00b0b10b420400c0ad07e2070a02030172010161ff0151fd0141fb01335609f30301a98703b4a400649b00120900a0af0097f00009db0f20005eb35406a0231ab0721a70711a90731af0701ad06f5a10505ab0d45c908805c06847802945a02145001276c03d74e03774401835609f1b302298703b4cc0244ae00f4a40067f00009db0f20005eb1b00ab06801b2ff0d32fd0d22fb0d12f90d02f70cf1ae0231a90a31ad0f61a70a23010a14840c64300c54580c47780c36280c274c06a1ab0f341a03540602e3fe02f3f202a44702d46e08745a02145204e45001220400c73b0607620ce61203f74e0375fe0367460535f602c7440182070a02030172010161ff0151fd0141fb01335609f30301a1b302298703b4d805e4c202b4ae00f4ac0684a60194a400649b00120900a7f00009db0f20005eb1b00ab05c06813f2fa01b2f913e2f713d2ff07b2fd07a6f00790580080570255a108630301a05b00798703b0004513001ad05c0f60041530381570cd15504f54e0cc54b0cb54c0ca00400d00306369f0c969d0622aa0f56ab0f60090f42a50f32a30aa15913c3fb08540b,
0x12a90e774704e15b0932ab06269c06315905945307415504f54c0413fc01c5f406574501245102505600805906145f0307530542a500c00200d00506e05d04440b01d41304541704644702d60303960b05260f03a73b04300901f0ac00b3f301e0b10055eb02a0ab0535ae0e95a30ab5a10865970495430152a30132ad00e15d00300701193300220400a35609f05b00798703b4bf0204bb0284b30104a60194a400649b0010af0097f00009db0f20001b01ad04e0312a405715a05a41304c3000f615909d55b09c00401440b01d0ad05460304075203045e06105800805d0885c806f0570253f301e0b100547802941a03540602e3fe02f4500123fc01c5ae0e95a10865eb06876c03d61203f5fe0365f602c7440185f40272a30132ad00e93300220400a35609f05b00798703b4cc0244c202b4b30104ae00f4a60194a400649b0017f00009db0f20001b01ad0ab05316746709b75b16670616560a04520400a35609f4bb0287f00009db0f20004133010ab05904c03045e0997530406fe09860201d40a04d6aa0f52ab1642a50e430001b2ff07b2fd07a2fb0b06b70e36f00792f90af7180b20040144170460ad05d60f0e875e04b46a04a05800805d0d40b10055eb0680570251b106447802945a0214500123fc01c76c03d74e0377440185f40270aa0472f70ae5c90785ba0775aa0735a105b2a30132ad00e93300220400a35609f30301a05b00798703b4cc0244bf0204b30104ae00f4a400649b0017f00009db0f20005961a90471636c41622a60332ab0622a90e769c0633fc01c4240e65f406561c0e574501276d02945102547909a2a500c00200d05600800506e05904a05d04440b01d41304541704646b04b44702d60303960b05260f03a75f05d73b04300901f0ac00b3f301e0b10055c90785ba0775a105b5eb02a5430152a30132ad00e15d00300701193300220400a35609f05b00798703b4cc0244bf0204bb0284b30104a400649b0010af0097f00009db0f20005961a90aa0470ba4310bb00400d00305f6290bc0090663f202a0b000b0ad04373a0345430156d00a42ad00e15d00300701193300220400a4d805e49b0010af0097f00009db0f20005eb0aa02a16130001b2ff06d2fd06c2fb0552f90a56e60b13f301e5eb06073a02d4460422f70ad0580080570325ab05c05d0505a007145a02145001274e03774401820400a35609f30301a05b00798703b4ae00f4a400649b0017f00009db0f20005961a70ab04203045e0997530406fe09860201d40a04d6aa0f52ab1602a50966b515f6990e241515e3f909460d15d5f115c3000a275c15b7400df46e08746815a44c0e07620ce45204e7460530040140ad0675b815959c0dd05800805703245a02174e0370aa0260b10055eb03473b0b35ab05c05d0442a30132ad00e93300220400a35609f05b00798703b4c202b4bd1584b30104ae00f4a60194a104749b0017f00009db0f20005964461a70420b535406a3f202a20400a00073a5eb03400b0ad0670b100549b0010af0097f00009db0f20005ea1a70aa0260c05aa03205600805908359e08205b00798703b00045b44e1ab05c0171575b61560580080570255a107605b00798703b0004664511af05c01609215a0041590da1570bf15508115303415d00393300220400a00054301500d00304100901f54d09354309215a0581590593f301e5eb06a35509741a03540602e3fe02f3fc01c61203f5fe0365f602c5f40270aa00b2a500c2a301315d00300701193300220400a4c202b4ae00f4a60194a40060af0097f00009db0f20000b00ac00401406a3550975ea01e0b10663f201f00807d54303415200415b0dc1590db1570b615507c15d00393300220400a9db0f20002a301306a3550975ea01e0b10663f201f00807d54303415200415507c2a204c15904215702615b03115d00393300220400a9db0f20002a500400c00c2070a02030172010161ff0151fd0141fb0135ea0050b005649b00120900a7f00009db0f200020400a08b1fa00c20108d1ff08c20308f1fd08e5ed08a60303960f03a0ac00b0ab07520705635609f4bf0204b301049d08920900a0af0097f00009db0f20002040b00560d91fe00c1fb0d82030d72010d61fd0d55fe0365f6,
0x103473b0600aa02a5ea03c1b000249b0017f00009db0f20000000f01580042a80331551702ab0ef2a70ee15b0ed1570911530ec57416f6a60eb5560904240e640602e61c0e55fe09576d02974f02147909a2a500c00200d45b01705600800506e05d04405908340b01d41304541704644f08444702d5c90f159e08260303960b05260f03a74306973b0431aa02300901f0ac00b1af0161a90473f301e0b10051a70261ad04e5970495eb02a0ab0065430152a30132ad00e15d00300701193300220400a35609f1b302205b00798703b4cc0244bf0204bb0284b30104ae00f4a304849b0010af0097f00009db0f20001b000216e56216d15200415503e6b316c2a40332ab01b15b0c72a90bd30104c15909d6ab04d41201a55b09c1570cd2a716b40b01d60304054b0cb69b16a3fb0857520300040145f30c845e0610ad06974208405800844e01705d0505ae0c15a007241a0353fe02f4500123fc01c05709a5c90f11aa0231a704200901f3f301e0b10055eb06847802976c03d61203f45a02174e03740602e5fe0365f602c7440185f40271af0161a90475970491ad04e5430152a30132ad00e15d00393300220400a35609f1b302205b00798703b4cc0244c202b4b30104ae00f4a60194a40064a304849b0017f00009db0f20001b00ab00603815200415504f54e0cc54c0ca69f0c969d06215d00393300220400a0003ff3fd2ab15a15815600501b03115a05a2a405715909d55b09c2a30132ad00e93300220400a00041b41240a4073ff3fd3f200501a0996fe09845f03075304060201d40a06e41704660f0e80040140ad06b75e04b41304c30001b75a09b46a04a2ff0d346601605800805d0880570250b10055eb0681b10644780294500123fc01c76c03d7440185f40270aa0322fd0d22fb0d12f90d02f70cf5c80705ba0ea5a10762a30132ad00e93300220400a35609f30301a05b00798703b4cc0244bf0204bb0284b30104a400649b0017f00009db0f20005961af01604154d04f1540041590f02a80332ab0ef2a70ee15b0ed1570911530ec6a60eb55609040602e5fe09574f02145b0323fc01c5f406505600805904a46b04b75f05d5ab1697450122a500c00200d45101600506e05d04440b01d41304546709b41704644702d60303960b05275b06b60f03a73b04300901f0ac00b3f301e0b10055ba0ea5eb02a5430152a30132ad00e15d00300701193300220400a35609f05b00798703b4bf0204bb0284b30104ae00f4a400649b0010af0097f00009db0f20005961af0aa03205154f0381520041571683fe02f5f60e12a6033]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293979872 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293979872) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293979872 12 c_Sw_m5s3_4293979872 (by decide +kernel)

theorem lb_m5s3_4293979872 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293979872 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293979872 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293979872

def f_m5s3_4294962912 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962912 : List ℕ := [0x1bd2b99a000000000007f2bd46a20048800009e00000009180000000000000000000000009e80000000048400009f00000000000000002a800000000000000096cb2572a948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172b6db000000000000000000000000000000000000000000000000bb00000000000000000000000000000000000021ae0d0917e000012f000000000000000000000016b710000000002b37c012e0000000006d80000000000000000000000000035400000000000000000000000000000002d8011a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000458000000000000000000000000000000000000000000005bc0000000000000ac802ba37a60023e000000000007800000c20000000000000000000000000000000000000010a9600000023a0000000003861c80011e0000000007e80000006080000000000000000000000000000000004400000000030000000000166000000000005f800006f12da03a1c17184360000000e2602f978ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc005ce06ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000760015b5a339e9960000000007e000000000000000000000000000a4800a6a4ae56cf600a5000d2cf003380000000000000528000000000000000000000000000000000001f00000005900000000024e000052248cc509d8ea00a1d0a83409f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001794900168000000000000000000000000000000000000000000000005b8000000000000000000000000000000000bc385de6c00000015700000000000000000000000006d00368d600004e1bd746900000009b0000000000000000000000000004d0000000000000099001605958960ae200885828080600c0c0b,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000003d4000000601740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000032df400003ba9c000000000c87f000000000000000000000000000758000066bd800000026d180000353fc00002894800000000194a6000000000000000000000000000000000000641f4000000002c600004ea500000000004988000a80000000e0000000000004723c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ec0000000010c0000000000000000000000000000000000000000000000000000000000000000000002e756810000000000000000000000000000000000000000000004c400f1770028a0055a1c00000000261580000000000000000000000000006c80001540051000b637350000071001d4001e000000000001bb370000000000000000000000000000000000006c4d400000000000000000266000000000314a8000000000010a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b0000000000000000008008800ed000022e00000006800a78000119000000000000000000000000000000020621005380000c1e0a2c00390a801538e4600047000007e00a800000005e8022a00000000000000000000000006600a88000000002f228001f002a400000000000898006400a68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc00f6b3d980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be20cf2004fbdc00009d8000078000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ec0000000000000000000000000000000000000000000000000000000000002ea0000000000000000000000000000000000000000000000000000000000002c48ca38000000000012e460000000000000000000000272e05620564e3000000000000000000b0bcde89b4ca612c361a8a04e2d1300000000000000000000000000000000000000000000000000e472b99cee874930c64b25121f2c963a75f09e4e0018ac6000000000000010882552a501706e35da1016b2a2aad169c697d1b04c9a4b0c4987c2402000021610038140000870381418bb80128010008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0000000000000000000000000000000000000000000000000002240000000000000000000000003e80000000000000078000000000002e000000000000000000000004c000000000010a068000109840003c000041c0000000000015000020c19000020a048943e222400000000000000017e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000003c8b40000000000000000000000000000000000000000000000000000000000000000000000008a00000000000000000000000000000000000000000016ab757c00002080000004d14000000000052740000000000000000000000000000000000400000000456200000001800000001d13c0000000005e730000000000000000000000000000000000001d9380000000000000000b0c40000000001a868007a39b480000000000000002e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962912 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962912

def c_Sw_m5s3_4294962912 : List ℕ := [0x110869d0552aa0152a91072a70d32a51062a31053f513d3f713c3fb13b40313a6e91396eb0c76ef0c94040823fc0ae3f30543fe0ad6f80646f00696f70636e70536f20650580050570515a90ac5a30525a10681ae0073000e22ad00d15d0090070171ad0c11ab0c01a90bf1a70a09330751b300605b00498709200045945645345144e44a4484463542041b005c0c713800800a0050e154d13700303b00069c3fd2a815900610813600400a0090df54a1350003fa2a61570060020df13400400a0090ab5461330003f62a41550060020ab13200400a0090805441310003f42a21530060020801305540e015800b1570df1550ab15308000800a00512f6a212e00303b15d00900701715b08169d0de0009324054023fd2a92a62a42a21070d354c0dd15600b1550ab15308000800a0030aa0050dc15d00900701715b0a91590db6a506769a0da0009324053fd3fa2a72a42a20d300b1550d915308054f0d800800a00303b69d12d0050d715d00900701715b0a81590d61570d56960d40009323ff3fd3f62a52a21060d30080d254c0d115200b1570a71550d015d00915b07f1590cf0009323ff3fd3f42a310512c2aa0152a912b2a712a2a51292a31280006d02ac0cb00505907e0570515a607d5a10ce05b0049870920004564511ad05c0c10050570a60590a55a906659e0a405b00498709200045944e1ab05c0c000505705105907c5a10cd59a07b05b00498709200045144a1a905c0bf12759812605800505704c5a307a05b0049870920004534481a705c0a00071ad0a31a707a1ab0661a90795a20655a80640580050570501af04b6f90786f30cc6f10a22fe0102fd1052fb0c12f90c02f70bf30112505d0485970741b112430300f1b300605b00498709200093345945645345144e44a4484460751231ae0071ad0cb1ab0a01a90751a70741b30069870920005971b00740071ad0cb1ab0a01a90751a707459604805c0050590630570501af0626f60776f10a11b300605b0049870920004564514462fd2fa2f82f61b01050071ab0a01a90751a70ca5960485a909f05c0050590c96ee1220570761af04a1ad0c86f909e1b300605b00498709200045944e4462fb2f82f61b00c10071a90751a707459604805c0050570506f11210590c76ea1201af0491ad0c61ab09d1b300605b00498709200045144a4462f92f61b00c004805c0c55970741a60071af0471ad09c1ab09b1a90c41b30069870920004534484462f71b00bf0c15fb0730ac0020ab04e5f511f4ab0164a400c0af0017f00009db1040002010b00be11e5fc04f0aa0020ad0725f20c04ac00e4a301d0af0017f00009db1040001ff0b00bd11d5f404e0aa0020ad04d5ee0bf4a400c49f0140af0017f00009db1040001fd0b00bc11c5f60c30aa0020ad0615ec0be4a601249d0180af0017f00009db1040001fb0b00bb0132030c22010c11ff0c01fd0bf1fb0be5f402f5fb0735f30725ef04d5ed0610ac0020ab03974511b35201f35511a0b10195eb10735110634f0bc34d0bb34b1053571192070bd2050089320924ab0164a400c4a301d49f01449d01849b00335901e2090110af0017f00009db1040009870920082040132070bd93209220301c20101b1ff02d1fd0601fb01a2090119db1040009875eb10701320301c20101b1fb01a1fd0451ff0965ea0190b00020ad02874a1180ab03974511734f0bc34d0bb20709a2050274ab0164a400c49b0032090110af0017f00009db10400098735110601320301c20101b1ff02d1fb01a1fd0455ea0190b00020ab09974d1160ad02e7420bc34d0bb2070982050264ac00e4a301d49b0032090110af0017f00009db10400098734f0bc01320301c20101b1ff02d1fd0601fb01a5ea0190b00020ad03a73e0bb0ab03920709720502c7450464a400c49f01449b0032090110af0017f00009db10400098734d0bb01320301c20101b1fb01a1ff0961fd0455ea0190b00020ab04474711534f0bc74311434d0bb73f1130ad02b73c1122070952050254a601249d01849b0032090110af0017f00009db10400098734b1051117ee11044610f7ed10e05a10d7f100349a10c3f209400609393209298610b0ae10a7f31097eb1087e91077e71067e51057e31040009db104,
0x10230b00020ad03c73a0313560b12071586d00cb5800c92ad00d15d0090ab04f9330085fd0360070f09870924d80224ac00e49b0030af0017f00009db1040004594474042050a902145908474c04005c0bb5fd0364050aa45202074603f5f70413ff06d00200a0051574500294030ef44703174402f5fb07373b03c0ac0020ab04e5f50373fd10855215654f06c15800b1530a91550bc69d05535601f15d0092a90b735503534d02c34f02635102735303434b02593300815703b6a50424ac00e4ab0164a60124a400c49b00335901e0af0017f00009db1040002ab2a220515a0b000800605508405c0bb45202074603f5f70413ff0b545002974402f5f50373fd03b00200a00515545802140b08a44703174c04060308973b03c0ac0020ab04f5fd0364050af69f0b435601f35503534d02c34f02635102735303434b0259330936a504269d05555a0b65550ee4b30884ac00e4a60124a400c49b00335901e0af0017f00009db1040002ab2051570b000800603b08405c0bb45202045002974603f74402f5f70415f50373ff0b53fd03b0020ab2a51544580213f708744703174c0405ef04d73b03c0ac0020ab04f5fd03635601f4050af35503534d02c34f02635102735303434b0259330086a504269f0b469d05555506b4ac00e4a60124a400c49f01449b00335901e0af0017f00009db1040002ab2051550b00080060bc0646f90820580053000100570512ff04b2fd0622fb04a2f90492f70475a90ac5a10681ae0071ad0c11ab0c01a90bf1a70a045802145703344f03e44b03244903d74c04074b02874302e73f03a73d02b0ac0020ab04f35601f34d02c34f02635102735303434b0255fd0363550351b10a830300f1b300605b0049870924ac00e4ab0164a301d49f01449d01835901e0af0017f00009db1040004534514042050b005c0bb00a0030860050ed0006a45544050080060af0656f30ad0580053000100570512ff04b2fd0622fb04a2f90492f70475a30525a10681ae0071ad0c11ab0c01a90bf1a70a01b10a805d08445202045002945802145703344f03e44b03244903d44703174603f74402f74c04074b02874302e73f03a73d02b73b03c0ac0020ab0595f70415f50375fd03660b0433ff0b53fd03b4050aa41308500208035601f6a504269f0b469d05535503534d02c34f02635102735303434b0259330085630b330300f1b300605b0049870924ba02a4ac00e4ab0164a60124a400c4a301d49f01449d01849b00335901e0af0017f00009db1040002ab2a22051530b00080060a90e82f60102f90e72fb0e62fd0e52ff0e43010e330300f9870920001b105c0a80c35f70413ff1530aa0020ad0615ec0b23f408054f06a00400a4a601249d0180af0017f00009db10400069e2a22051530b00080060020800832aa0152a70a92a50a80090305430af2ad00d2a90812a307f0009323f215b0830300080835430af15a00b1570df1530801550ab15910800303b69d0552aa0152a91072a70d32a51062a31053fc1523f51513f71503fb14f40314e3fe14d3f314c4040ec3540c705d0842ad00d15d00900701793307545802174c0405fd14b45202074603f5f714a45002945703344f03e44b03244903d44703174402f74b02874302e73f03a73d02b73b03c0ac0020ab04e5f50c22020132010be1ff0bd1fd0bc1fb0bb3560b19870924ac00e4ab0164a60124a400c4a301d49f01449d01849b0032090110af0017f00009db1040002062040b00750152ab0832a90812a70a92a50a82a307f15a00b1530d11570dd1550d91590843fd1493ff1483f21470091465a11454050eb1b00742ad00d15d0090070175a909f5a30ea59604800093245945345144605d08414400400a0030845540e05430580004043f31590080060840e954c0dd00400a0030845430b00003fc3f31570080060dd14354e0d900400a0030845430570003fe3f31550080060d90d154d0e900400a0030845430560003fc3f31530080060d114215a00b15914115714015513f15313e00058015c0c90102f70e82f90e72fb0e62fd0e52ff0e43010e31b00c730300f98709200045945645345144e44a44844635420405c0c70300080835430af15a00b1570df1550ab15308000303b159,
0x11b10a805d02c0009323001a715a15815202707a1a60071ab0661a90791af0521ad0a31b10a805d02c1b30069870920005a95a30260050590fe0570766f00fd6f908205d02c05b0049870920004594504043fd3010170da2a60152a50d42ab05569b0dc6970d715b0833fb0fc3f70873f30245f30725ef04d5eb0380ac0020ab02600400a2a90b72a30fb0070176a50272ad00d0b103c9330084a301d49f01449b0030af0017f00009db10400020500800200a0e169d0de3fc0375f404e0aa0020ad04d5ee0873f60ab2a80152a30d054d17315402715b0312ab0422a70672a509000400a2ad00d0070170b103c9330084a400c49f0140af0017f00009db1040006a52050080020270812a80152a307f2ad00d2ab0422a70672a50900009326a515b0310d215200b1570a72a203115902715d0099330080006a520515a1540080020270fa56309115600b15308041204360a0590aa0020ad08960208a40a1726b317169f1706aa0ba2a801500400a1590272ad00d15d0090070170b103c9330082ab0422a70672a50904ba02a4b30880af0017f00009db1040006a52a220515a15400800203116f2a80152a30cf2ab0422a70672a50902ad00d0009326a51590080270db2a60152a50d615800b1530261570ee40616e15506b5540ed5fe16d4040365fc04f2ab05515b0832ad00d15d0090070173f30244120430b103c9330082a90b72a30fb5eb02560a0594ba02a4ae0f94ac00e7f00009db1040006a42050ab00800502616c2a60152a516b6b20fa5630b30004134072ac2aa2a82a21530050260536e605405800530001005704c2ff04b2fd0622fb04a2f90492f70475a30521ae0071a70481ad0511ab0641a908445a16a44703146608f45802145202045002935601f34f02635102735303435503534b02575a0f174e16974c09973b1683f216734d0460b103c7460447440391b10a805d02c30300f1b300605b0049870924ba02a4ae0f94ac00e4a60124a400c49b00335901e7f00009db1040005eb2050ab0250102ff0a23010546f00696e70530580050570512fb0c82f90c65a10ce2fd0f82f709c05d02c30300f05b0049870920004514463f31ad0510f57060f42fc0102ff0786f80643010546e70530580050570b92fb0f72f909d2f709b5b70b85a906605d02c30300f05b0049870920004674594463f31ab0640c42f60102fd0a16f00695a10cd3010542ff0782fb09e2f90f66e70536f80640580050570a65a907905d02c30300f05b0049870920004594514463f31a90841662fa0102f91652ff0cc2f70c52fd0f57060f45b71643010546e70536f206505800505704c5a307a05d02c30300f05b00498709200046745b4534463f31a704808d00400a00308e6d00cb5800c943108c00908b2ad00d15d0090070179330086290234d80227f00009db1040002050b103c00a00308e00508d6d00cb5800c92ad00d15d00900701743108c00908b93300820409f6290230b002c4d80227f00009db10400005d02c03c0ac0020ab03974502935601f34d02c45104834f02635102735303434b0253550352040754a400c35901e0af0017f00009db1040000b005d02c08445802145202074c0997460440aa0020ad03c35601f3550350b10a934d02c34f02635102735303434b02520409f4ac00e4a601235901e0af0017f00009db10400045105d0481631b007459604859816244703173b03c44903d3f50b220409f73d02b5ed06149d01849b0037f00009db1040003570ad05d03c00a00308e00508d6d00cb5800c92ad00d15d00900701700908b93300843108c20409f6290234d80227f00009db1040004510b105d0a916120601320301c20101b1ff02d1fd0601fb01a5ea0190b007549b0032090117f00009db10400020405d09f16035601f3530f33550f235109a34f09834b09534d09720607535901e9db1040002040b007515f46608f75a0f10aa0020ad03c73a03135601f3550350b115e5b615d5fc15c1ae0071b10eb1ab15b1a915a4040a91ad1591a70ca5a30ea4460845a909f34d02c34f02635102735303434b0259330081b30069870924ba02a4ac00e49b00335901e0af0017f00009db10400045945345120505d08400a00308e00508d43108c00908b629,
0x10a805d02c1b300605b0049870924ba02a4ab01649d01849b0030af0017f00009db10400074c4534510aa00f00f2fd0171aa0071ad0c145703374b0280ac0020b103c2040261a90bf44b03234d04673f0107440711af01535601e1b10a805d02c1b30069870924ab0160af0017f00009db1040007474513001a60aa00f0071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fb01a1fd0456290235ea0190b00755970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db10400074744a34c2040260071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fb01a1fd04562902320503c5ea01934d0460b00027440710ad03a35601e5970741b10a805d02c1b300605b0049870924d802249f01449b0032090110af0017f00009db10400074773f4510aa0100102ff0262fb0f72f909d2f709b59e0a405d02c30300f9870920007474513002fc1ab0aa00f0071ad05f1ab05e1a905d1a705c5d505b48505a20601320301c20101b1ff02d1fb01a1fd04562902320503c5ea0190b00020ad02e74203e1af06844e0a55a00690580050570506f10a234d04674407135601e1b10a805d02c1b300605b0049870924d80224a301d49b0032090110af0017f00009db10400074759f4512ff0aa0260636f60770580050570506f10a105d02c05b0049870920004564512fd01704b2fe0102fd0622fb04a2f90492f704705d02c30300f9870920003001af0150102ff04b2fb04a2f90492f70471ae0071a70271a907b1ad07d2fd07759b07c5a707e6f706305800505702630101515906c15306a1ab0c045802174c04054e06d15b0833fe04145703344f03e44b0323f30245f603f74b02874302e73f03a5eb0380ac0020ab0447470204530175fd0360b103c93300835601e1b10a805d02c30300f1b300605b0049870924ac00e4ab0164a60124a301d49f01449b0030af0017f00009db10400040420500300e0102ff04b2fb04a2f90492f70471ae0071a907b1ad07d2fd07759b07c5a707e6f70630580050570263010171ab0c01a70a04580213fc03745703344f03e44b03244903d74c0405f402f74b02874302e73f03a73d02b0ac0020ab0397450294510bb5fd0360b103c35601e1b10a805d02c30300f1b300605b0049870924ac00e4ab0164a400c4a301d49f01449d0180af0017f00009db10400045340420500301717a0580050570766f21796f908205d02c05b0049870920004594524043ff3010151016aa0ba40b08a2a80156030892a71002a50d52a30a72ad00d2ab03b0ac0020ab05960b04341308500200a0b103c93300820403500709456309155a0b60090305430b04ba02a4b30880af0017f00009db1040003f215a15700d0071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fd0601fb01a6290235ea0190b00755970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db1040003f220403500b1590581570b015505715305654203000800a00303115b0832ad00d15d0099330080004134053fd3f220503100b15906c15306a00054f15c15a15615403417815800b1530b315b17715d00993317615709115506b5620855540860004134053fd2ac0030310152a90ba2ab03b6ab10100709440b08a3f30246030895eb0380ac0020ab05960b0434130852a710056309155a0b615600b15506b55408600200a0090d82a51062a31052ad00d15d0090b103c93300815906c15306a4ba02a4b308849b0030af0017f00009db10400054f4054023ff3fd3fa3f63f420515a01f01f3530f33550f235109a34f09834b09534d0972060b198709235901e9db10400035601e0f82fc0102f709c1ac0071a702715906c15306a54e06d15b0833fe0413f30245f603f5eb0380ac0020b103c2040e29330930ab04474702045304c5a30261af0ac1ab0661a90793550ec2ff0782fb09e2f90f60070f05a80a674c0ff6f80761b10a805d02c30300f1b30069870924a601249b0030af0017f00009db10400045940435730005700302617515600b15517415d009,
0x106b15403455408654e06d40400e00200a00903054300515700d15b0833fe0413f30245f603f5eb03815d0090ac0029330080b103c2040040ab04474702045300c35601e4a601249b0030af0017f00009db10400000000b15905815505715305615700d15b0833f30245eb03815d0090ac0029330080b103c2040040ab04474702045300c35601e4a601249b0030af0017f00009db1040005430050071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1fb01a6290231ff0961fd0455ea0190b007534f18234d18174702045300c35601e5970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db1040002040040071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e2060131ff02d1fd06020301c20101b1fb01a6290235ea0190b007520500c5970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db10400045300c00b15905815505715305654203000800a00300e4050313fc0375f402f15700d15b0833f30245eb0380ac0020ab03974502945100f41201015d0099330080b103c35601e4a400c49b0030af0017f00009db10400045320500c0b81aa0071a91801ad0a35b60b95a204c0560050590171af0153010101a70a046608f45703344f03e44b03244903d75a10374b02874302e73f03a73d02b60b0433fc0375f402f0ac0020ab0397450290b103c45100f35601e1b10a805d02c1b300605b0049870924ba02a4ab0164a400c4a301d49f01449d0180af0017f00009db10400045341220501007b1a80071ab0a41ad07d59b07c59f0a55a707e1b10a805d02c1b300698709200045644e44a1ae1a60590170fe05800505717f6f00fd70717e05d02c05b0049870920004674504123fd30101000b15905815505715305654203000800a00300e15700d40503115b0833f30245eb02515d0093fc0374120439330082040750b102362817d60a0595f404e0aa00f4d80224ba02a4a400c7f00009db10400045345100f00b15905815505715305654203000800a00306d54f01f3fe0ad3fc0ae6f20656f006905800505704c5a30525a10684030ef3fb0fc3f70873f50b23000151ae0071ad0c15fb0735f30725ef04d5ed0614040bb1ab0c015700d1a70a015b08345703344f03e44903d3f302474b02874302e73d02b5eb0380ac00215d0090b103c9330082040261a90bf45802134d04644b03273f01074c00f74407174610235601e1b10a805d02c1b300605b0049870924ab0164a301d49f01449d01849b0030af0017f00009db1040004534510aa00f0506f10ae3fd03141204360a10375b08f4670b95b70b81aa0071af0525a204c05600505917c6f817b30000f4590ff1ad0c11a70a045703344903d3f302474b02873d02b5eb0380ac0024040bb0b103c2040261a90bf44b03273f01034d04674610274407135601e1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962912 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962912) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962912 12 c_Sw_m5s3_4294962912 (by decide +kernel)

theorem lb_m5s3_4294962912 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962912 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962912 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962912

def f_m5s3_4294766304 (x : Fin 5 → Bool) : Bool := (4294766304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294766304 : List ℕ := [0x1000000000000000000000015b210000000000000000004a80000000000000000000000000000000000024800000000000000000306008a800000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa0000584000000000000000000014daf8000000000000000000000000000000000000000000000000000000000000000000000000000058000000000000000000000018a006b800000000002a200000000000000000000000000000000008459b2d916c0063d48000000000000000000000000000000000000000000000000000000000000000000000000000000002d93a000000000000000000b58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec0000000000000000000000000000000000000000000000000000000000000000000000000000000020e006d8ac000000000000000000000000000000000000000000114000000000000000002b600a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000148a10000000000000000000000000000000000000a80000000000000848000083000028200000000000000000000000000000000000000000000000000020c002e0440000000028c008400000c6a1d14014b0000000000000000000000000000000000000000000000000000004b000014a002ee920000000be00000000000a38000102180a44823110844000870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d80000000000000000000000000000000000000000000000000000000000ad000ed543ab363400000000000000000000000000000918000000000011c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003319600a980154000000000a3292a4000000000009100000000000000000000000000000611507800284ee0000000012a0047944000000000004a00000000000000000000000000000000000024c000000000000000001900000555404e371b4d800000000000b8000016f000000000000000000000000000000000000000000000000000000000000000000000000000000000bc800000000000000000000000000000000000000000000002d5746e501b4000000000000000001735f802e4000000000000000000000000000000000000000000000000000000000000000000000000815f00000000000000000000000005e801b20000002f0d60000000000000000000000000000000000cf2b8b5660000000015c000000000000000000000000000000000000002dc00009f4f400002a801a2d2b8934fc9f0b02432080b810180e,
0x1000000000000000000000000000000000000000000000000000000000015e0000470010b0000194000000000000000000000000001270000000000000000000021d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d00000000042d640000570021a00001440000000011089000000000000000000000000000ac00000000042800002855c0000560021800002ac0000000011a8c0000000000000000000000000000000000004522c00000000000000060992000000000b077002320000000d600000000000b70000000000000000005b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f400000000000000000000000000000000000000000000000000000000000000000005880167c0001040000000000000000000000000014e0000001604c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168806f00000000000000000000000000000000c40000000d86e8000000a780000000021000000000000000000000000000000000000000006825c00b5b192c00c33f8000000a80000000bf8000000000000000000000000000000000000000000000000000002e00000000027e0000000ac0000000002c768000000000009800004ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000000000000000000000000000000000000000004100000000000000000025000000000000000000000cc0000001fc0000000000000000000000000000000000000000000000000000000000000000000000000000000ca0000000000000000000000000000000000000000000004000000000000000000000150000000001ee000000076e20000000f900000000000000000000000000000000005300000000000001e600001f400007ebe000f50000062000000000007b0000000320000000000000000000007400000000000003d000002480000000000000007900164e09e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b00000a5002900000000000000000000000000000128000000000000011e00000019c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b8014e00530000000000025200910000000000000090000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000818e40000004d000000000000000045225118844c00000000000007f8000000000000000000009f0080a75389b4d1740000000000000000000000000000000000000000000000000000000000000d0de70389c8e733994c6612f974b6592b9349649208fc6c000000000000023980703723001aad469b0982c0af57400fb7d3f00400003a8649e0c00c0000748540e0b00001d80f0d84800004c80400b1000000166000000000000000000000000000000000000000000000000000000000000000000000000bb80000000000000000000000000000000000000000000000000000d0000000000000000000000000000d4000000000002f0000000001e8000000000000000000000000000000000000000000000700000000000000000000000000a000000000000000f0000000000004c000000000000000000000001400000000000e80a00000e7730003a0000394c20000000001000001c81300001c606783bde369000000000000027338b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f0000000000000000000000000000000000000000000000000000000000000000000000000e800001780000001f0f600000000000000000000000000068000000137a60000000001217400000000000000007c0000000000000000000000000000000000000000000000000000000000000000000000000000000c62e0000000000000000000000000000000000670000001363d4140000708000000352e40000000004e000000000000000000000000000001f80000df00000006906c100000c080000001e1680000000003e00000000000000000062000000000002f000001296c0000000000000000cc860000000000a75802ac799a800010f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294766304 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294766304

def c_Sw_m5s3_4294766304 : List ℕ := [0x10027f00009db0e20002030b009c14160302d0ac0030ab0b85fd1404b301b4ac01d0af0027f00009db0e20001ff0b009b0082ab0412a905800069f2ac2a62a42a209813f56a08100200d0050b75460b600041b3f61550080060720082a70372a503615a0162ab0412a30b52a905715908069e0b46ab0b355b07f00400d00913e2ad00e93309854507100307e15705615502c00054e41440a3ff3f415c15200607113d15a01615913c15705615502c00054e54515c15207100d00902b00307e00505554f0b254405454307d0003ff3f43f215300607013b3f202835406e00073a5eb20506f09b48413a43013930006e77813862813746a04075e13645a03f74e1354470b173b13446e03541a02a4060294580534520523fe01045007c76207b61207a5fe07974c0697460685f600c74403b0aa0030b11333f20282040180ad07820709a2030232010221ff0211fd0201fb01f3560994d80b04c20194be0344ae0274ac01d4a60044a401349b0052090170af0027f00009db0e20005eb35406e0722f60152f90712fb0702fd06f2ff06e1b009c30301498703100046f46b45b45945345144630006e0071ad04d1a906c1a706b1af0751ab0745960af5bf0ae05c09c1b300698703100046f46b45b4594534514463001b009c1322fe0152fd1312fb1302f912f2f712e1ae0071a909d1ad0a31ab09e1a709c3030141b300698703100046f46b45b4594534513001b005c09c0ab6f10ac05800b0570aa2fe0152fd12d2fb12c2f912b2f712a5a112930301405b00a9870310004513001ad05c0a31282fe0152fd1276f80ad70a1262fb1252f91242f71235bb12205800b0570505a905130301405b00a98703100046b4593001ab05c09e1212fa0152fd1202f911f2f711e6f80ad5a90a82ff0ac6f00ab05800b0570aa5a111d30301405b00a9870310004594513001a905c09d0a62fe0152fb0a52fd0a42f90a36fa11c70e11b2f711a5bf11905800b05704f5ab0a95a307630301405b00a98703100046f45b4533001a705c09c0071ab0511a90a81af0a71ad0771a70765a80505a204f05600b05d09c0591182f71172ff0a62fb0a56fa1162fd0a42f90a370e1156e61141b109b1b300605b00a98703100048545945345144643141b4073ff3f330109b1131ae0071a71121ad1111ab1101a910f1b30069870310002fe2fc2fa2f82f61b005d09c10e5d410d05c0339870310004854313011b109b0153010332f70722f90712fb0702fd06f2ff06e1b00071ad0a25a910c1a70a15a110b1af0751ab0745bf10a1a90a05a310945910845110705800b05709a46f1064531055fd1045f510305d1024461016130735f703e0b004e3560993030141b300605b00a9870314c20194ac01d4a60044a40137f00009db0e20005eb20709a0153010332f70722f90712fb0702fd06f2ff06e1b00071af09f1ad04d1ab06d1a906c1a706b59606a3030141b300698703100044705c05709a09e34d09a34f09b34b09935109c3531003550ff2060fe98703135909d9db0e20003560990182030232010221ff0211fd0201fb01f5ea0090b00030ad03d75a0fd0ab03b7450fc35209e3550fb3510e634f0e534d0e434b0e33570fa2070f92050019320314bb03c4a401349b00535909d2090170af0027f00009db0e20009870310182030232010221ff0211fd0201fb01f5ea0090b00030ad02674a0f80ab03b7450f720500193203120709c4ab0254a401349b0052090170af0027f00009db0e20009873510e60182030232010221ff0211fd0201fb01f5ea0090b00030ab06974d0f60ad01e7420f520500193203120709b4ac01d4a301c49b0052090170af0027f00009db0e200098734f0e50182030232010221ff0211fd0201fb01f5ea0090b00030ab03b7450f40ad02473e0f320500193203120709a4a401349f00f49b0052090170af0027f00009db0e200098734d0e40182030232010221ff0211fd0201fb01f5ea0090b00030ab0687470f20ad03273c0f12050019320312070994a600449d01249b0052090170af0027f00009db0e200098734b0e30f07ef0ef7ed0ee4460ed3f20ec05a0eb7f100549a0ea0060989320319860e90ae0e87f30e77eb0e67e90e57e70e47e50e37e30e20009db0e2,
0x100015400501f0082ab0462a304515a0161530545450552a71642a51633f505e15908055b07f2a90576ab0b315705669f1625ed04200909640b04354f04a60302d3ff0182ad00e15d01a9330012040174b301b49d0127f00009db0e20001540ad00501f07a61302a41b1616bb1600aa0030ad0425ec05e3f405556b0d954405415201615b0362a40082a70231590592ab0412a90582a30b569e0b400400d00307e54f03b1570180b103e15501f00904e5f605b2ad00e15d01a0070119330012040174c20194a600449d0120af0027f00009db0e20003ff0180c34060295fe0796a70d60aa0030ad0425ec05e3f40555570d854405415201615b03715d01a9330012040174ae02749d0120af0027f00009db0e20002a71581561540b000502315f6b715e41604460e06775f04046b02145a03f74e0665ff0294070d76a70d62a60082ab0412a905869e0c200200d0050b745703a46706546904945f06444f03044d06344b0393f709544904874b02675b03d75d04775306274301e74106173f0245ef05a73d0320ac0030ab01f46e0357620232a515d2a315c54d15b5460b605d0220b103e00904e5f605b5550d52ad00e15d01a0070119330012040173560994be0344bd02e4bb03c4b301b4ae0274ab0254a60044a301c4a106049f00f49d0120af0027f00009db0e20003ff15501f0082ab0412a90582a70d42a50d32a30d22ad00e93300120401700069f1590590d015a0161590d115307d54202b3f302f5eb06e35505c15705615502c54f0cf0b103815d01a9330012040179db0e20003ff00904e06e5ea02f35505c3f202b0b10380080462aa0082a905f2a70372a50362a30455430d015a0161590ce1530b22ad00e15d01a9330012040179db0e200054f15615403b0082ab0462a905f2a70372a50362a304515a0161550721570180090cf1590ce54e07141515a15307060d0b941a02a40b0433f70953f505e61205d60302d5ef05a5ed0420ac0030ab07b3f302f5eb06e35505c0b103e5f605b2ad00e15d01a0070119330012040174c20194bd02e4b301b4a600449f00f49d0120af0027f00009db0e20007623ff0230a21ac0071a90a01a70a11b11591af0751ab0745a91585a31575a11565bf0ae45805374c06945205274606845007c74403b46e03541a02a76207b61207a0aa0030ad15573a0b14460af5970223f302f5eb06e35505c2040173560991b30069870314c20194ac01d4a60044a401349b0050af0027f00009db0e20000b005d0221541b00071af09f1a906c1a706b1ad04d1ab06d1b30069870310005973f20220333000151b00072fb0941ab0931a90922f90911ad0902fd08f2ff08e2f70cd1af08d6ef08c59f08b59b08a6eb0895a70886f70877090865b908505800b0570211a70203030141b300605b00a98703100046f46b46846645e45b45644e44c44a44840605c0211531ac0071ab1521a90cc1b10cb1af0ca5be0c95aa0841b300698703100046f46b45b4061a60570210a95aa08405600b0590c85980c705b00a98703100045b4481a705c0201512a80082a71502ab0c669c14f6a414e00400d0030834040825fc0b83fc0c55f40592ad00e0070119330012040174ac01d4a40137f00009db0e200055454c2a42a20ab00801f14d6b714c41604460e14b2a80082ab0c46a60c34060295fe0790aa0030ad02d60204340a07f00400d0030c269f0980b103e5f605b2a70c12a50c02a30bf5670be55a0bd5570bc2ad00e0070119330012040174be0344b301b4ae0274a60040af0027f00009db0e20003ff15700801801820709a2030232010221ff0211fd0201fb01f5ea0090b004e49b0052090177f00009db0e200020401714a1fc0182011491fb1485f40590aa0030ad05a5ee09d20309c1ff09b20704e3560994a401349f00f2090170af0027f00009db0e20002040b004e1472000181fb14660302d5ed0420ac0030ab09d20309c1ff09b20704e0b10bb1fd0ba3560994b301b49f00f49d0122090170af0027f00009db0e20005ee20409d1451fa01820114420309c1ff09b20704e0b10bb1fd0ba5f600c5f40593560994a60044a401349f00f2090177f00009db0e20005ee2040ab09d14360d0b90ac0030ab0595f51424bd02e4a40130af,
0x15a70886f70870ac0030b101374b0e11ab00e0ab00c5f70103ff0189330012040173560993030141b30069870314bd02e4a60044a301c49f00f49d0120af0027f00009db0e200045605c05901204b00200d3f20280090385ea00900504a54e02c54304c1540083ff01800701193300120401749b0057f00009db0e200074a0b101304b00200d3f20280090385ea0090b00030ad01e74203044e08b05800b05700e59e09300504a54e02c54304c1540080ab00c5f70103ff01800701193300120401735609905b00a9870314a60044a301c49b0050af0027f00009db0e20001ab05c00e0824050835fc0e000200d00902b0ac0033f302f0b10095eb06f74d05373b0df45905044706a5a905159706d00504a5550d554e02c54304c1540080ab00c5f70103ff0180070119330012040173560994ac01d4a600449b0050af0027f00009db0e20001ab05700e02354202b3f302f5eb0780ac0030b103800800d00501f0030080ab00c5f70103ff0180070119330012040174a600449b0050af0027f00009db0e200015400800b05705005908b5a905159e0931aa0361ad01a45007c7441805f50c546f02141a17f3fd17e1a702047617d46a0406ba17c69d0c645a03f76a17b75e0672aa00874e06661b17a60f0442a90575ff0294231794170976ab0dd4070dc40b04345f06446706544d0632a70c12a50c02a30bf57317856a0db5670be55a0bd5570bc45805374c0e05fd08240508355517760302d75306275b03d74106115601645703a46904944f03044b03944904874b02675d04774301e73f02473d0320ac00305d0220b10095eb02800902b3f304b5430230ab00c5f70103ff0182ad00e93300120401735609905b00a9870314ca1764be0344bd02e4bb03c4b301b4ae0274ac01d4ab0254a60044a40134a301c4a106049f00f49d01249b0050af0027f00009db0e20001540030080333000151b00072fd08f2fb0941a90922f90916f70876ef08c59b08a6eb08945703a44f03044b03974b02674301e73f0240ac0030b10732f70cd6120da1af08d2ff08e5b908570908605800b0570360ab00c5f70103ff0189330012040173560993030141b300605b00a9870314c20194ab0254a60044a301c49f00f0af0027f00009db0e200047746e46845b44c41b4061ac1aa1a605c0360cb1b00071af0ca1a91755aa0845c61741b300698703100047745b4061ac1aa1a605703604d59606a4460df73a06f5ea0090b00030ad0de74705245304f05600b0590885a60905a30770ab00c5f70103ff01893300120401735609905b00a9870314a600449b0050af0027f00009db0e20004564511ad05c01a0462aa0082a905f2a70372a50362a304515a01615303e1590410ac00305d0220b10095eb0283f304b00200d00909654f03b00501f5430230ab00c5f70103ff0182ad00e15d01a0070119330012040174a600449b0050af0027f00009db0e200015615401603f74e06645b0215ff0294070d76a70c446e03576205d61302a41b0812aa0082a70d42a50d32a30d256b17346a04075e06760f0444170975671722a90576ab0dd55a08045f06445703a46706546904940b04344f03044d06344b03944904875306274b02675b03d75d04760302d74301e74106173f02473d0322ad00e9330012040173560994c20194be0344bd02e4bb03c4b301b4ae0274ab0254a301c4a106049f00f49d0127f00009db0e20001590ad05c0080030410d956a08141a02a61205d76303546f02146a04075e06760f04441709756717145a03f74e0665ff0294070dc5570d845703a46706546904945f06444f03044d06344b03944904874b02675b03d75d04775306274301e74106173f02473d0322040173560994c20194be0344bd02e4bb03c4b301b4ae0274ab0254a301c4a106049f00f49d0127f00009db0e20001530ad05c00303e0082ab0462a905f2a70372a50362a304515a0161590d100909654f03b15717015307d3ff0182ad00e15d01a93300120401700054315402316f15201615916e58116d57f16c43116b42f16a15b1696291686271671570db56b16641b0da6130730b00030ad01f0ab00c5f70103ff01815d01a9330012040174d80b04d61654c20194a60040af0027f00009db0e2,
0x103a74b0264560060ac00305d0220b10050ab00c5f70103ff0189330012040173560994ab0254a60040af0027f00009db0e200000004b00200d3f20280090385ea00900504a54e02c54304c1540083ff01800701193300120401749b0057f00009db0e20000b10050c95bf0cc46e0351a800776205d1b11831af0a71ad0771a707661302a5a204f41b07200902b4520523f70953f302f7460de5ef05a5eb07805600b0ac0030b10131ab00e05901274b0e154304c1540080ab00c5f70103ff0180070119330012040173560991b300605b00a9870314c20194a600449f00f49b0050af0027f00009db0e200045605c0060333000151b00071af08d2ff08e2fb0941a90922f90912f71821a70c75b90857090866ef08c59b08a6eb0896e91815990c846904944f03044b0394490481ad0902fd08f75d04774301e73f02473d032]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294766304 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294766304) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294766304 12 c_Sw_m5s3_4294766304 (by decide +kernel)

theorem lb_m5s3_4294766304 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294766304 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294766304 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294766304

def f_2 (x : Fin 5 → Bool) : Bool := (4293979872 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4293979872

def f_3 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294962912

def f_1 (x : Fin 6 → Bool) : Bool := (18446743708586802176 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294766304 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294766304

def f_6 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294962912

def f_4 (x : Fin 6 → Bool) : Bool := (18446744052184185856 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938382242356228699536228352 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (36 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [8, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101152__k8

theorem PEqualNP.Outside.V_meta_101152__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938382242356228699536228352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938382242356228699536228352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101152__k8.upper, PEqualNP.Outside.V_meta_101152__k8.lower_0⟩
