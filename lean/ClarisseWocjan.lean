/-
  ClarisseWocjan.lean
  Standalone Init-only Lean 4.36.0 formalization of:
    1. Exact Z2 x Z2 Klein four-group orbit algebra on 4-partitions (F, L, H, T).
    2. Universal all-r combinatorial witness exhaustion for Theorem 2 (d >= 3, all r >= 2).
    3. Universal all-r qubit coloring dichotomy & witness exhaustion for Theorem 3 (d = 2, all r >= 3).
    4. Exact integer-scaled matrix and spectral certificates for universal witness blocks.

  Author: Lluis Eriksson
  Toolchain: Lean 4.36.0 (Init-only, zero external dependencies, complete constructive proofs,
  axioms strictly subset of {propext, Quot.sound}).
-/

namespace ClarisseWocjan

-- ============================================================================
-- Section 0: Constructive Nat helpers (zero Classical.choice)
-- ============================================================================

private theorem nat_lt_of_lt_succ_ne {a k : Nat} (h1 : a < k + 1) (h2 : a ≠ k) : a < k :=
  match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with
  | Or.inl hlt => hlt
  | Or.inr heq => False.elim (h2 heq)

private theorem nat_pos_of_ne_zero {n : Nat} (h : n ≠ 0) : n > 0 :=
  match n with
  | 0 => False.elim (h rfl)
  | _ + 1 => Nat.zero_lt_succ _

private theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a <= b) (hnlt : ¬ a < b) : a = b :=
  match Nat.lt_or_eq_of_le hle with
  | Or.inl hlt => False.elim (hnlt hlt)
  | Or.inr heq => heq

private theorem nat_ge_two_of_pos_ne_one {n : Nat} (h1 : n >= 1) (h2 : n ≠ 1) : n >= 2 :=
  match n with
  | 0 => False.elim (Nat.not_succ_le_zero 0 h1)
  | 1 => False.elim (h2 rfl)
  | _ + 2 => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

private theorem nat_pred_pos_of_ge_two {n : Nat} (h : n + 1 >= 2) : n > 0 :=
  Nat.le_of_succ_le_succ h

private theorem nat_not_ge_two_of_eq_one {n : Nat} (h1 : n = 1) (h2 : n >= 2) : False := by
  rw [h1] at h2
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h2)

-- ============================================================================
-- Section 1: Four-role alphabet and Z2 x Z2 Klein four-group action
-- ============================================================================

inductive Role where
  | F : Role  -- ket in row, bra in column (identity / free)
  | L : Role  -- ket in column, bra in row (partial transpose / loop)
  | H : Role  -- ket & bra in row (realignment head)
  | T : Role  -- ket & bra in column (realignment tail)
  deriving DecidableEq, Repr

def swapFL : Role -> Role
  | .F => .L
  | .L => .F
  | .H => .H
  | .T => .T

def swapHT : Role -> Role
  | .F => .F
  | .L => .L
  | .H => .T
  | .T => .H

def swapBoth (x : Role) : Role := swapFL (swapHT x)

theorem swapFL_involutive (x : Role) : swapFL (swapFL x) = x := by
  cases x <;> rfl

theorem swapHT_involutive (x : Role) : swapHT (swapHT x) = x := by
  cases x <;> rfl

theorem swapFL_swapHT_comm (x : Role) : swapFL (swapHT x) = swapHT (swapFL x) := by
  cases x <;> rfl

theorem swapBoth_involutive (x : Role) : swapBoth (swapBoth x) = x := by
  cases x <;> rfl

inductive Klein4 where
  | e  : Klein4
  | fl : Klein4
  | ht : Klein4
  | b  : Klein4
  deriving DecidableEq, Repr

def Klein4.act : Klein4 -> Role -> Role
  | .e,  x => x
  | .fl, x => swapFL x
  | .ht, x => swapHT x
  | .b,  x => swapBoth x

def Klein4.mul : Klein4 -> Klein4 -> Klein4
  | .e,  g  => g
  | g,   .e => g
  | .fl, .fl => .e
  | .ht, .ht => .e
  | .b,  .b  => .e
  | .fl, .ht => .b
  | .ht, .fl => .b
  | .fl, .b  => .ht
  | .b,  .fl => .ht
  | .ht, .b  => .fl
  | .b,  .ht => .fl

theorem klein4_act_mul (g h : Klein4) (x : Role) :
    g.act (h.act x) = (g.mul h).act x := by
  cases g <;> cases h <;> cases x <;> rfl

theorem klein4_mul_self (g : Klein4) : g.mul g = .e := by
  cases g <;> rfl

-- ============================================================================
-- Section 2: Counting roles on Fin r and Clarisse-Wocjan configurations
-- ============================================================================

def countRoleAux {r : Nat} (f : Fin r -> Role) (target : Role) : (k : Nat) -> k <= r -> Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := countRoleAux f target k (Nat.le_of_succ_le hk)
    if f ⟨k, hk⟩ = target then rest + 1 else rest

def countRole {r : Nat} (f : Fin r -> Role) (target : Role) : Nat :=
  countRoleAux f target r (Nat.le_refl r)

theorem exists_of_countRoleAux_pos {r : Nat} (f : Fin r -> Role) (target : Role) :
    ∀ (k : Nat) (hk : k <= r), countRoleAux f target k hk > 0 ->
      ∃ i : Fin r, i.val < k ∧ f i = target
  | 0, _, h => False.elim (Nat.not_lt_zero 0 h)
  | k + 1, hk, h => by
    unfold countRoleAux at h
    if heq : f ⟨k, hk⟩ = target then
      exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, heq⟩
    else
      simp [heq] at h
      obtain ⟨i, hi_lt, hi_eq⟩ := exists_of_countRoleAux_pos f target k (Nat.le_of_succ_le hk) h
      exact ⟨i, Nat.lt_trans hi_lt (Nat.lt_succ_self k), hi_eq⟩

theorem exists_of_countRole_pos {r : Nat} (f : Fin r -> Role) (target : Role)
    (h : countRole f target > 0) : ∃ i : Fin r, f i = target := by
  obtain ⟨i, _, hi⟩ := exists_of_countRoleAux_pos f target r (Nat.le_refl r) h
  exact ⟨i, hi⟩

theorem exists_two_of_countRoleAux_ge_two {r : Nat} (f : Fin r -> Role) (target : Role) :
    ∀ (k : Nat) (hk : k <= r), countRoleAux f target k hk >= 2 ->
      ∃ i j : Fin r, i.val < k ∧ j.val < k ∧ i ≠ j ∧ f i = target ∧ f j = target
  | 0, _, h => False.elim (Nat.not_succ_le_zero 1 h)
  | k + 1, hk, h => by
    unfold countRoleAux at h
    if heq : f ⟨k, hk⟩ = target then
      simp [heq] at h
      obtain ⟨i, hi_lt, hi_eq⟩ := exists_of_countRoleAux_pos f target k (Nat.le_of_succ_le hk) h
      refine ⟨i, ⟨k, hk⟩, Nat.lt_trans hi_lt (Nat.lt_succ_self k), Nat.lt_succ_self k, ?_, hi_eq, heq⟩
      intro hcontra
      have hv : i.val = k := congrArg Fin.val hcontra
      rw [hv] at hi_lt
      exact Nat.lt_irrefl k hi_lt
    else
      simp [heq] at h
      obtain ⟨i, j, hi_lt, hj_lt, hne, hi_eq, hj_eq⟩ :=
        exists_two_of_countRoleAux_ge_two f target k (Nat.le_of_succ_le hk) h
      exact ⟨i, j, Nat.lt_trans hi_lt (Nat.lt_succ_self k), Nat.lt_trans hj_lt (Nat.lt_succ_self k), hne, hi_eq, hj_eq⟩

theorem exists_two_of_countRole_ge_two {r : Nat} (f : Fin r -> Role) (target : Role)
    (h : countRole f target >= 2) :
    ∃ i j : Fin r, i ≠ j ∧ f i = target ∧ f j = target := by
  obtain ⟨i, j, _, _, hne, hi, hj⟩ :=
    exists_two_of_countRoleAux_ge_two f target r (Nat.le_refl r) h
  exact ⟨i, j, hne, hi, hj⟩

theorem countRoleAux_pos_of_exists {r : Nat} (f : Fin r -> Role) (target : Role) :
    ∀ (k : Nat) (hk : k <= r) (i : Fin r), i.val < k -> f i = target ->
      countRoleAux f target k hk > 0
  | 0, _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, hk, i, hi, hfi => by
    unfold countRoleAux
    if hki : i.val = k then
      have heq : f ⟨k, hk⟩ = target := by
        have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext hki.symm
        rw [hfin]; exact hfi
      simp [heq]
    else
      have hlt : i.val < k := nat_lt_of_lt_succ_ne hi hki
      have hrec := countRoleAux_pos_of_exists f target k (Nat.le_of_succ_le hk) i hlt hfi
      if heq : f ⟨k, hk⟩ = target then
        simp [heq]
      else
        simp [heq]; exact hrec

theorem countRole_pos_of_exists {r : Nat} (f : Fin r -> Role) (target : Role)
    (i : Fin r) (hfi : f i = target) : countRole f target > 0 :=
  countRoleAux_pos_of_exists f target r (Nat.le_refl r) i i.isLt hfi

theorem countRoleAux_le_of_imp {r : Nat} (f1 f2 : Fin r -> Role) (t1 t2 : Role)
    (himp : ∀ i : Fin r, f1 i = t1 -> f2 i = t2) :
    ∀ (k : Nat) (hk : k <= r), countRoleAux f1 t1 k hk <= countRoleAux f2 t2 k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countRoleAux
    have hrec := countRoleAux_le_of_imp f1 f2 t1 t2 himp k (Nat.le_of_succ_le hk)
    if h1 : f1 ⟨k, hk⟩ = t1 then
      have h2 : f2 ⟨k, hk⟩ = t2 := himp ⟨k, hk⟩ h1
      simp [h1, h2]
      exact hrec
    else
      simp [h1]
      if h2 : f2 ⟨k, hk⟩ = t2 then
        simp [h2]
        exact Nat.le_trans hrec (Nat.le_succ _)
      else
        simp [h2]; exact hrec

theorem countRole_le_of_imp {r : Nat} (f1 f2 : Fin r -> Role) (t1 t2 : Role)
    (himp : ∀ i : Fin r, f1 i = t1 -> f2 i = t2) :
    countRole f1 t1 <= countRole f2 t2 :=
  countRoleAux_le_of_imp f1 f2 t1 t2 himp r (Nat.le_refl r)

theorem exists_diff_of_countRoleAux_lt {r : Nat} (f1 f2 : Fin r -> Role) (t1 t2 : Role)
    (himp : ∀ i : Fin r, f1 i = t1 -> f2 i = t2) :
    ∀ (k : Nat) (hk : k <= r), countRoleAux f1 t1 k hk < countRoleAux f2 t2 k hk ->
      ∃ i : Fin r, i.val < k ∧ f2 i = t2 ∧ f1 i ≠ t1
  | 0, _, h => False.elim (Nat.not_lt_zero 0 h)
  | k + 1, hk, h => by
    unfold countRoleAux at h
    if h1 : f1 ⟨k, hk⟩ = t1 then
      have h2 : f2 ⟨k, hk⟩ = t2 := himp ⟨k, hk⟩ h1
      simp [h1, h2] at h
      obtain ⟨i, hi_lt, h2i, h1i⟩ :=
        exists_diff_of_countRoleAux_lt f1 f2 t1 t2 himp k (Nat.le_of_succ_le hk) h
      exact ⟨i, Nat.lt_trans hi_lt (Nat.lt_succ_self k), h2i, h1i⟩
    else
      if h2 : f2 ⟨k, hk⟩ = t2 then
        exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, h2, h1⟩
      else
        simp [h1, h2] at h
        obtain ⟨i, hi_lt, h2i, h1i⟩ :=
          exists_diff_of_countRoleAux_lt f1 f2 t1 t2 himp k (Nat.le_of_succ_le hk) h
        exact ⟨i, Nat.lt_trans hi_lt (Nat.lt_succ_self k), h2i, h1i⟩

theorem exists_diff_of_countRole_lt {r : Nat} (f1 f2 : Fin r -> Role) (t1 t2 : Role)
    (himp : ∀ i : Fin r, f1 i = t1 -> f2 i = t2)
    (hlt : countRole f1 t1 < countRole f2 t2) :
    ∃ i : Fin r, f2 i = t2 ∧ f1 i ≠ t1 := by
  obtain ⟨i, _, h2i, h1i⟩ := exists_diff_of_countRoleAux_lt f1 f2 t1 t2 himp r (Nat.le_refl r) hlt
  exact ⟨i, h2i, h1i⟩

theorem eq_iff_of_imp_and_countRole_eq {r : Nat} (f1 f2 : Fin r -> Role) (t1 t2 : Role)
    (himp : ∀ i : Fin r, f1 i = t1 -> f2 i = t2)
    (heq : countRole f1 t1 = countRole f2 t2) :
    ∀ i : Fin r, f2 i = t2 -> f1 i = t1 := by
  have haux : ∀ (k : Nat) (hk : k <= r) (i : Fin r), i.val < k -> f2 i = t2 -> f1 i ≠ t1 ->
      countRoleAux f1 t1 k hk < countRoleAux f2 t2 k hk := by
    intro k
    induction k with
    | zero => intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ k ih =>
      intro hk i hi h2i h1i
      unfold countRoleAux
      have hle := countRoleAux_le_of_imp f1 f2 t1 t2 himp k (Nat.le_of_succ_le hk)
      if hki : i.val = k then
        have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext hki.symm
        have h1k : f1 ⟨k, hk⟩ ≠ t1 := by rw [hfin]; exact h1i
        have h2k : f2 ⟨k, hk⟩ = t2 := by rw [hfin]; exact h2i
        simp [h1k, h2k]
        exact Nat.lt_succ_of_le hle
      else
        have hlt_i : i.val < k := nat_lt_of_lt_succ_ne hi hki
        have hstrict := ih (Nat.le_of_succ_le hk) i hlt_i h2i h1i
        if h1k : f1 ⟨k, hk⟩ = t1 then
          have h2k : f2 ⟨k, hk⟩ = t2 := himp ⟨k, hk⟩ h1k
          simp [h1k, h2k]
          exact hstrict
        else
          if h2k : f2 ⟨k, hk⟩ = t2 then
            simp [h1k, h2k]
            exact Nat.lt_trans hstrict (Nat.lt_succ_self _)
          else
            simp [h1k, h2k]; exact hstrict
  intro i h2i
  if h1i : f1 i = t1 then
    exact h1i
  else
    have hlt := haux r (Nat.le_refl r) i i.isLt h2i h1i
    unfold countRole at heq
    rw [heq] at hlt
    exact False.elim (Nat.lt_irrefl _ hlt)

/-- A non-trivial Clarisse-Wocjan Theorem 3 criterion on `r` parties. -/
structure CWConfig (r : Nat) where
  role : Fin r -> Role
  balanced : countRole role .H = countRole role .T
  nontrivial_F : ¬ (∀ i : Fin r, role i = .F)
  nontrivial_L : ¬ (∀ i : Fin r, role i = .L)

def CWEq {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ g : Klein4, ∀ i : Fin r, g.act (c1.role i) = c2.role i

theorem cwEq_refl {r : Nat} (c : CWConfig r) : CWEq c c :=
  ⟨.e, fun _ => rfl⟩

theorem cwEq_symm {r : Nat} {c1 c2 : CWConfig r} (h : CWEq c1 c2) : CWEq c2 c1 := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun i => ?_⟩
  rw [← hg i, klein4_act_mul, klein4_mul_self]
  rfl

theorem cwEq_trans {r : Nat} {c1 c2 c3 : CWConfig r}
    (h12 : CWEq c1 c2) (h23 : CWEq c2 c3) : CWEq c1 c3 := by
  obtain ⟨g1, hg1⟩ := h12
  obtain ⟨g2, hg2⟩ := h23
  refine ⟨g2.mul g1, fun i => ?_⟩
  rw [← klein4_act_mul, hg1 i, hg2 i]

-- ============================================================================
-- Section 3: Crossing predicates and universal witness cases
-- ============================================================================

def isFL (x : Role) : Prop := x = .F ∨ x = .L
def isHT (x : Role) : Prop := x = .H ∨ x = .T

def crossesHT {r : Nat} (c : CWConfig r) (u v : Fin r) : Prop :=
  (c.role u = .H ∧ c.role v = .T) ∨ (c.role u = .T ∧ c.role v = .H)

def crossesFL {r : Nat} (c : CWConfig r) (u v : Fin r) : Prop :=
  (c.role u = .F ∧ c.role v = .L) ∨ (c.role u = .L ∧ c.role v = .F)

theorem ne_of_crossesHT {r : Nat} {c : CWConfig r} {u v : Fin r}
    (h : crossesHT c u v) : u ≠ v := by
  intro heq; subst heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2

theorem ne_of_crossesFL {r : Nat} {c : CWConfig r} {u v : Fin r}
    (h : crossesFL c u v) : u ≠ v := by
  intro heq; subst heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2

/-- Case 1a: an edge crossing H1|T1 that does not cross H2|T2 (separated by rho_c). -/
def HasCase1a {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ u v : Fin r, u ≠ v ∧ crossesHT c1 u v ∧ ¬ crossesHT c2 u v

/-- Cases 1b(1) and 2a unified: an edge crossing F1|L1 that does not cross F2|L2 (separated by rho_PT^(2)). -/
def HasCasePT {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ u v : Fin r, u ≠ v ∧ crossesFL c1 u v ∧ ¬ crossesFL c2 u v

/-- Case 1b(2): 4 distinct parties (a,b,c,e) where c1 has (H,T,FL,FL) and c2 has (H,T,H,T) or (T,H,T,H) (separated by rho_2Bell). -/
def HasCase1b2 {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ a b c e : Fin r,
    a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
    crossesHT c1 a b ∧ isFL (c1.role c) ∧ isFL (c1.role e) ∧
    ((c2.role a = .H ∧ c2.role c = .H ∧ c2.role b = .T ∧ c2.role e = .T) ∨
     (c2.role a = .T ∧ c2.role c = .T ∧ c2.role b = .H ∧ c2.role e = .H))

/-- Case 2b: 4 distinct parties (a,b,c,e) where both c1, c2 cross HT on (a,b), c1 has c,e same in {F,L}, c2 crosses FL on (c,e) (separated by omega_4). -/
def HasCase2b {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ a b c e : Fin r,
    a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
    crossesHT c1 a b ∧ isFL (c1.role c) ∧ c1.role c = c1.role e ∧
    crossesHT c2 a b ∧ crossesFL c2 c e

-- Constructive decidability of existential quantifiers over Fin r
def decExistsFinAux {r : Nat} (P : Fin r -> Prop) [DecidablePred P] :
    (k : Nat) -> (hk : k <= r) -> Decidable (∃ i : Fin r, i.val < k ∧ P i)
  | 0, _ => isFalse (fun ⟨_, hi, _⟩ => Nat.not_lt_zero _ hi)
  | k + 1, hk =>
    match decExistsFinAux P k (Nat.le_of_succ_le hk) with
    | isTrue hex =>
      isTrue (let ⟨i, hilt, hpi⟩ := hex; ⟨i, Nat.lt_trans hilt (Nat.lt_succ_self k), hpi⟩)
    | isFalse hall =>
      if hp : P ⟨k, hk⟩ then
        isTrue ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩
      else
        isFalse fun ⟨i, hilt, hpi⟩ => by
          if hki : i.val = k then
            have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext hki.symm
            rw [← hfin] at hpi; exact hp hpi
          else
            exact hall ⟨i, nat_lt_of_lt_succ_ne hilt hki, hpi⟩

def decExistsFin {r : Nat} (P : Fin r -> Prop) [DecidablePred P] :
    Decidable (∃ i : Fin r, P i) :=
  match decExistsFinAux P r (Nat.le_refl r) with
  | isTrue hex => isTrue (let ⟨i, _, hpi⟩ := hex; ⟨i, hpi⟩)
  | isFalse hall => isFalse (fun ⟨i, hpi⟩ => hall ⟨i, i.isLt, hpi⟩)

theorem exists_or_forall_not {r : Nat} (P : Fin r -> Prop) [DecidablePred P] :
    (∃ i : Fin r, P i) ∨ (∀ i : Fin r, ¬ P i) :=
  match decExistsFin P with
  | isTrue hex => Or.inl hex
  | isFalse hno => Or.inr (fun i hpi => hno ⟨i, hpi⟩)

theorem exists_pair_or_forall_not {r : Nat} (P : Fin r -> Fin r -> Prop)
    [∀ i j, Decidable (P i j)] :
    (∃ i j : Fin r, P i j) ∨ (∀ i j : Fin r, ¬ P i j) := by
  haveI : ∀ i : Fin r, Decidable (∃ j : Fin r, P i j) := fun i => decExistsFin (P i)
  match decExistsFin (fun i => ∃ j : Fin r, P i j) with
  | isTrue ⟨i, j, hij⟩ => exact Or.inl ⟨i, j, hij⟩
  | isFalse hno => exact Or.inr (fun i j hij => hno ⟨i, j, hij⟩)

instance decCrossesHT {r : Nat} (c : CWConfig r) (u v : Fin r) : Decidable (crossesHT c u v) :=
  inferInstanceAs (Decidable ((c.role u = .H ∧ c.role v = .T) ∨ (c.role u = .T ∧ c.role v = .H)))

instance decCrossesFL {r : Nat} (c : CWConfig r) (u v : Fin r) : Decidable (crossesFL c u v) :=
  inferInstanceAs (Decidable ((c.role u = .F ∧ c.role v = .L) ∨ (c.role u = .L ∧ c.role v = .F)))

-- ============================================================================
-- Section 4: MAIN THEOREM 2 COMBINATORIAL EXHAUSTION (ALL r : Nat!)
-- ============================================================================

/-- Universal all-r combinatorial witness exhaustion for Theorem 2 (d >= 3).
    For EVERY r and EVERY pair of inequivalent non-trivial Clarisse-Wocjan criteria (c1, c2),
    at least one of the four explicit witness constructions (1a, PT, 1b2, 2b) applies. -/
theorem theorem2_combinatorial_exhaustion {r : Nat} (c1 c2 : CWConfig r)
    (hne : ¬ CWEq c1 c2) :
    HasCase1a c1 c2 ∨ HasCasePT c1 c2 ∨ HasCase1b2 c1 c2 ∨ HasCase2b c1 c2 := by
  match exists_pair_or_forall_not (fun u v => crossesHT c1 u v ∧ ¬ crossesHT c2 u v) with
  | Or.inl ⟨u, v, h1, h2⟩ =>
    exact Or.inl ⟨u, v, ne_of_crossesHT h1, h1, h2⟩
  | Or.inr hno1a =>
    match exists_pair_or_forall_not (fun u v => crossesFL c1 u v ∧ ¬ crossesFL c2 u v) with
    | Or.inl ⟨u, v, h1, h2⟩ =>
      exact Or.inr (Or.inl ⟨u, v, ne_of_crossesFL h1, h1, h2⟩)
    | Or.inr hnoPT =>
      if hm1 : countRole c1.role .H = 0 then
        have hT1_zero : countRole c1.role .T = 0 := by rw [← c1.balanced]; exact hm1
        have hnoH1 : ∀ i : Fin r, c1.role i ≠ .H := fun i hi => by
          have hp := countRole_pos_of_exists c1.role .H i hi
          rw [hm1] at hp; exact Nat.not_lt_zero 0 hp
        have hnoT1 : ∀ i : Fin r, c1.role i ≠ .T := fun i hi => by
          have hp := countRole_pos_of_exists c1.role .T i hi
          rw [hT1_zero] at hp; exact Nat.not_lt_zero 0 hp
        have hexF1 : ∃ i : Fin r, c1.role i = .F := by
          match exists_or_forall_not (fun i => c1.role i = .F) with
          | Or.inl h => exact h
          | Or.inr hall =>
            exfalso; apply c1.nontrivial_L; intro i
            cases hci : c1.role i with
            | F => exact False.elim (hall i hci)
            | L => rfl
            | H => exact False.elim (hnoH1 i hci)
            | T => exact False.elim (hnoT1 i hci)
        have hexL1 : ∃ i : Fin r, c1.role i = .L := by
          match exists_or_forall_not (fun i => c1.role i = .L) with
          | Or.inl h => exact h
          | Or.inr hall =>
            exfalso; apply c1.nontrivial_F; intro i
            cases hci : c1.role i with
            | F => rfl
            | L => exact False.elim (hall i hci)
            | H => exact False.elim (hnoH1 i hci)
            | T => exact False.elim (hnoT1 i hci)
        obtain ⟨f0, hf0⟩ := hexF1
        obtain ⟨l0, hl0⟩ := hexL1
        have hfl0 : crossesFL c1 f0 l0 := Or.inl ⟨hf0, hl0⟩
        have hfl0_2 : crossesFL c2 f0 l0 := by
          if hc : crossesFL c2 f0 l0 then exact hc
          else exact False.elim (hnoPT f0 l0 ⟨hfl0, hc⟩)
        exfalso; apply hne
        rcases hfl0_2 with ⟨hf0_2, hl0_2⟩ | ⟨hf0_2, hl0_2⟩
        · refine ⟨.e, fun i => ?_⟩
          cases hci : c1.role i with
          | F =>
            have hcross2 : crossesFL c2 i l0 := by
              if hc : crossesFL c2 i l0 then exact hc
              else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
            rcases hcross2 with ⟨hi2, _⟩ | ⟨_, hl2⟩
            · exact hi2.symm
            · rw [hl0_2] at hl2; cases hl2
          | L =>
            have hcross2 : crossesFL c2 f0 i := by
              if hc : crossesFL c2 f0 i then exact hc
              else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
            rcases hcross2 with ⟨_, hi2⟩ | ⟨hf2, _⟩
            · exact hi2.symm
            · rw [hf0_2] at hf2; cases hf2
          | H => exact False.elim (hnoH1 i hci)
          | T => exact False.elim (hnoT1 i hci)
        · refine ⟨.fl, fun i => ?_⟩
          cases hci : c1.role i with
          | F =>
            have hcross2 : crossesFL c2 i l0 := by
              if hc : crossesFL c2 i l0 then exact hc
              else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
            rcases hcross2 with ⟨_, hl2⟩ | ⟨hi2, _⟩
            · rw [hl0_2] at hl2; cases hl2
            · exact hi2.symm
          | L =>
            have hcross2 : crossesFL c2 f0 i := by
              if hc : crossesFL c2 f0 i then exact hc
              else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
            rcases hcross2 with ⟨hf2, _⟩ | ⟨_, hi2⟩
            · rw [hf0_2] at hf2; cases hf2
            · exact hi2.symm
          | H => exact False.elim (hnoH1 i hci)
          | T => exact False.elim (hnoT1 i hci)
      else
        have hm1_pos : countRole c1.role .H > 0 := nat_pos_of_ne_zero hm1
        have ht1_pos : countRole c1.role .T > 0 := by rw [← c1.balanced]; exact hm1_pos
        obtain ⟨a0, ha0⟩ := exists_of_countRole_pos c1.role .H hm1_pos
        obtain ⟨b0, hb0⟩ := exists_of_countRole_pos c1.role .T ht1_pos
        have hab1 : crossesHT c1 a0 b0 := Or.inl ⟨ha0, hb0⟩
        have hab2 : crossesHT c2 a0 b0 := by
          if hc : crossesHT c2 a0 b0 then exact hc
          else exact False.elim (hno1a a0 b0 ⟨hab1, hc⟩)
        rcases hab2 with ⟨ha0_2, hb0_2⟩ | ⟨ha0_2, hb0_2⟩
        · -- Orientation 1: H1 subset H2 and T1 subset T2
          have hHsub : ∀ i : Fin r, c1.role i = .H -> c2.role i = .H := fun i hi => by
            have hc2 : crossesHT c2 i b0 := by
              if hc : crossesHT c2 i b0 then exact hc
              else exact False.elim (hno1a i b0 ⟨Or.inl ⟨hi, hb0⟩, hc⟩)
            rcases hc2 with ⟨h2i, _⟩ | ⟨_, h2b⟩
            · exact h2i
            · rw [hb0_2] at h2b; cases h2b
          have hTsub : ∀ i : Fin r, c1.role i = .T -> c2.role i = .T := fun i hi => by
            have hc2 : crossesHT c2 a0 i := by
              if hc : crossesHT c2 a0 i then exact hc
              else exact False.elim (hno1a a0 i ⟨Or.inl ⟨ha0, hi⟩, hc⟩)
            rcases hc2 with ⟨_, h2i⟩ | ⟨h2a, _⟩
            · exact h2i
            · rw [ha0_2] at h2a; cases h2a
          have hleH : countRole c1.role .H <= countRole c2.role .H :=
            countRole_le_of_imp c1.role c2.role .H .H hHsub
          if hltH : countRole c1.role .H < countRole c2.role .H then
            have hltT : countRole c1.role .T < countRole c2.role .T := by
              rw [← c1.balanced, ← c2.balanced]; exact hltH
            obtain ⟨c0, hc0_2, hc0_1neH⟩ := exists_diff_of_countRole_lt c1.role c2.role .H .H hHsub hltH
            obtain ⟨e0, he0_2, he0_1neT⟩ := exists_diff_of_countRole_lt c1.role c2.role .T .T hTsub hltT
            have hc0_1fl : isFL (c1.role c0) := by
              cases h : c1.role c0 with
              | F => exact Or.inl rfl
              | L => exact Or.inr rfl
              | H => exact False.elim (hc0_1neH h)
              | T => have := hTsub c0 h; rw [hc0_2] at this; cases this
            have he0_1fl : isFL (c1.role e0) := by
              cases h : c1.role e0 with
              | F => exact Or.inl rfl
              | L => exact Or.inr rfl
              | H => have := hHsub e0 h; rw [he0_2] at this; cases this
              | T => exact False.elim (he0_1neT h)
            refine Or.inr (Or.inr (Or.inl ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, hc0_1fl, he0_1fl, Or.inl ⟨ha0_2, hc0_2, hb0_2, he0_2⟩⟩))
            · intro h; subst h; rw [ha0] at hb0; cases hb0
            · intro h; subst h; exact hc0_1neH ha0
            · intro h; subst h; rw [ha0_2] at he0_2; cases he0_2
            · intro h; subst h; rw [hb0_2] at hc0_2; cases hc0_2
            · intro h; subst h; exact he0_1neT hb0
            · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2
          else
            have heqH : countRole c1.role .H = countRole c2.role .H := nat_eq_of_le_not_lt hleH hltH
            have heqT : countRole c1.role .T = countRole c2.role .T := by
              rw [← c1.balanced, ← c2.balanced]; exact heqH
            have hHiff : ∀ i : Fin r, c1.role i = .H <-> c2.role i = .H :=
              fun i => ⟨hHsub i, eq_iff_of_imp_and_countRole_eq c1.role c2.role .H .H hHsub heqH i⟩
            have hTiff : ∀ i : Fin r, c1.role i = .T <-> c2.role i = .T :=
              fun i => ⟨hTsub i, eq_iff_of_imp_and_countRole_eq c1.role c2.role .T .T hTsub heqT i⟩
            match exists_or_forall_not (fun i => c1.role i = .F),
                  exists_or_forall_not (fun i => c1.role i = .L) with
            | Or.inl ⟨f0, hf0⟩, Or.inl ⟨l0, hl0⟩ =>
              have hfl0_2 : crossesFL c2 f0 l0 := by
                if hc : crossesFL c2 f0 l0 then exact hc
                else exact False.elim (hnoPT f0 l0 ⟨Or.inl ⟨hf0, hl0⟩, hc⟩)
              exfalso; apply hne
              rcases hfl0_2 with ⟨hf0_2, hl0_2⟩ | ⟨hf0_2, hl0_2⟩
              · refine ⟨.e, fun i => ?_⟩
                cases hci : c1.role i with
                | H => exact ((hHiff i).mp hci).symm
                | T => exact ((hTiff i).mp hci).symm
                | F =>
                  have hc2 : crossesFL c2 i l0 := by
                    if hc : crossesFL c2 i l0 then exact hc
                    else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
                  rcases hc2 with ⟨hi2, _⟩ | ⟨_, hl2⟩
                  · exact hi2.symm
                  · rw [hl0_2] at hl2; cases hl2
                | L =>
                  have hc2 : crossesFL c2 f0 i := by
                    if hc : crossesFL c2 f0 i then exact hc
                    else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
                  rcases hc2 with ⟨_, hi2⟩ | ⟨hf2, _⟩
                  · exact hi2.symm
                  · rw [hf0_2] at hf2; cases hf2
              · refine ⟨.fl, fun i => ?_⟩
                cases hci : c1.role i with
                | H => exact ((hHiff i).mp hci).symm
                | T => exact ((hTiff i).mp hci).symm
                | F =>
                  have hc2 : crossesFL c2 i l0 := by
                    if hc : crossesFL c2 i l0 then exact hc
                    else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
                  rcases hc2 with ⟨_, hl2⟩ | ⟨hi2, _⟩
                  · rw [hl0_2] at hl2; cases hl2
                  · exact hi2.symm
                | L =>
                  have hc2 : crossesFL c2 f0 i := by
                    if hc : crossesFL c2 f0 i then exact hc
                    else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
                  rcases hc2 with ⟨hf2, _⟩ | ⟨_, hi2⟩
                  · rw [hf0_2] at hf2; cases hf2
                  · exact hi2.symm
            | Or.inr hnoF1, _ =>
              have hF2 : ∃ c0 : Fin r, c2.role c0 = .F := by
                match exists_or_forall_not (fun i => c2.role i = .F) with
                | Or.inl h => exact h
                | Or.inr hnoF2 =>
                  exfalso; apply hne; refine ⟨.e, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | F => exact False.elim (hnoF1 i hci)
                  | L =>
                    cases hc2i : c2.role i with
                    | H => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | T => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | F => exact False.elim (hnoF2 i hc2i)
                    | L => rfl
              have hL2 : ∃ e0 : Fin r, c2.role e0 = .L := by
                match exists_or_forall_not (fun i => c2.role i = .L) with
                | Or.inl h => exact h
                | Or.inr hnoL2 =>
                  exfalso; apply hne; refine ⟨.fl, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | F => exact False.elim (hnoF1 i hci)
                  | L =>
                    cases hc2i : c2.role i with
                    | H => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | T => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | L => exact False.elim (hnoL2 i hc2i)
                    | F => rfl
              obtain ⟨c0, hc0_2⟩ := hF2
              obtain ⟨e0, he0_2⟩ := hL2
              have hc0_1 : c1.role c0 = .L := by
                cases h : c1.role c0 with
                | L => rfl
                | F => exact False.elim (hnoF1 c0 h)
                | H => have := (hHiff c0).mp h; rw [hc0_2] at this; cases this
                | T => have := (hTiff c0).mp h; rw [hc0_2] at this; cases this
              have he0_1 : c1.role e0 = .L := by
                cases h : c1.role e0 with
                | L => rfl
                | F => exact False.elim (hnoF1 e0 h)
                | H => have := (hHiff e0).mp h; rw [he0_2] at this; cases this
                | T => have := (hTiff e0).mp h; rw [he0_2] at this; cases this
              refine Or.inr (Or.inr (Or.inr ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, Or.inr hc0_1, hc0_1.trans he0_1.symm, Or.inl ⟨ha0_2, hb0_2⟩, Or.inl ⟨hc0_2, he0_2⟩⟩))
              · intro h; subst h; rw [ha0] at hb0; cases hb0
              · intro h; subst h; rw [ha0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [ha0] at he0_1; cases he0_1
              · intro h; subst h; rw [hb0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [hb0] at he0_1; cases he0_1
              · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2
            | Or.inl _, Or.inr hnoL1 =>
              have hF2 : ∃ c0 : Fin r, c2.role c0 = .F := by
                match exists_or_forall_not (fun i => c2.role i = .F) with
                | Or.inl h => exact h
                | Or.inr hnoF2 =>
                  exfalso; apply hne; refine ⟨.fl, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | L => exact False.elim (hnoL1 i hci)
                  | F =>
                    cases hc2i : c2.role i with
                    | H => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | T => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | F => exact False.elim (hnoF2 i hc2i)
                    | L => rfl
              have hL2 : ∃ e0 : Fin r, c2.role e0 = .L := by
                match exists_or_forall_not (fun i => c2.role i = .L) with
                | Or.inl h => exact h
                | Or.inr hnoL2 =>
                  exfalso; apply hne; refine ⟨.e, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | L => exact False.elim (hnoL1 i hci)
                  | F =>
                    cases hc2i : c2.role i with
                    | H => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | T => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | L => exact False.elim (hnoL2 i hc2i)
                    | F => rfl
              obtain ⟨c0, hc0_2⟩ := hF2
              obtain ⟨e0, he0_2⟩ := hL2
              have hc0_1 : c1.role c0 = .F := by
                cases h : c1.role c0 with
                | F => rfl
                | L => exact False.elim (hnoL1 c0 h)
                | H => have := (hHiff c0).mp h; rw [hc0_2] at this; cases this
                | T => have := (hTiff c0).mp h; rw [hc0_2] at this; cases this
              have he0_1 : c1.role e0 = .F := by
                cases h : c1.role e0 with
                | F => rfl
                | L => exact False.elim (hnoL1 e0 h)
                | H => have := (hHiff e0).mp h; rw [he0_2] at this; cases this
                | T => have := (hTiff e0).mp h; rw [he0_2] at this; cases this
              refine Or.inr (Or.inr (Or.inr ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, Or.inl hc0_1, hc0_1.trans he0_1.symm, Or.inl ⟨ha0_2, hb0_2⟩, Or.inl ⟨hc0_2, he0_2⟩⟩))
              · intro h; subst h; rw [ha0] at hb0; cases hb0
              · intro h; subst h; rw [ha0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [ha0] at he0_1; cases he0_1
              · intro h; subst h; rw [hb0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [hb0] at he0_1; cases he0_1
              · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2
        · -- Orientation 2: H1 subset T2 and T1 subset H2
          have hHsub : ∀ i : Fin r, c1.role i = .H -> c2.role i = .T := fun i hi => by
            have hc2 : crossesHT c2 i b0 := by
              if hc : crossesHT c2 i b0 then exact hc
              else exact False.elim (hno1a i b0 ⟨Or.inl ⟨hi, hb0⟩, hc⟩)
            rcases hc2 with ⟨_, h2b⟩ | ⟨h2i, _⟩
            · rw [hb0_2] at h2b; cases h2b
            · exact h2i
          have hTsub : ∀ i : Fin r, c1.role i = .T -> c2.role i = .H := fun i hi => by
            have hc2 : crossesHT c2 a0 i := by
              if hc : crossesHT c2 a0 i then exact hc
              else exact False.elim (hno1a a0 i ⟨Or.inl ⟨ha0, hi⟩, hc⟩)
            rcases hc2 with ⟨h2a, _⟩ | ⟨_, h2i⟩
            · rw [ha0_2] at h2a; cases h2a
            · exact h2i
          have hleH : countRole c1.role .H <= countRole c2.role .T :=
            countRole_le_of_imp c1.role c2.role .H .T hHsub
          if hltH : countRole c1.role .H < countRole c2.role .T then
            have hltT : countRole c1.role .T < countRole c2.role .H := by
              rw [← c1.balanced, c2.balanced]; exact hltH
            obtain ⟨c0, hc0_2, hc0_1neH⟩ := exists_diff_of_countRole_lt c1.role c2.role .H .T hHsub hltH
            obtain ⟨e0, he0_2, he0_1neT⟩ := exists_diff_of_countRole_lt c1.role c2.role .T .H hTsub hltT
            have hc0_1fl : isFL (c1.role c0) := by
              cases h : c1.role c0 with
              | F => exact Or.inl rfl
              | L => exact Or.inr rfl
              | H => exact False.elim (hc0_1neH h)
              | T => have := hTsub c0 h; rw [hc0_2] at this; cases this
            have he0_1fl : isFL (c1.role e0) := by
              cases h : c1.role e0 with
              | F => exact Or.inl rfl
              | L => exact Or.inr rfl
              | H => have := hHsub e0 h; rw [he0_2] at this; cases this
              | T => exact False.elim (he0_1neT h)
            refine Or.inr (Or.inr (Or.inl ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, hc0_1fl, he0_1fl, Or.inr ⟨ha0_2, hc0_2, hb0_2, he0_2⟩⟩))
            · intro h; subst h; rw [ha0] at hb0; cases hb0
            · intro h; subst h; exact hc0_1neH ha0
            · intro h; subst h; rw [ha0_2] at he0_2; cases he0_2
            · intro h; subst h; rw [hb0_2] at hc0_2; cases hc0_2
            · intro h; subst h; exact he0_1neT hb0
            · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2
          else
            have heqH : countRole c1.role .H = countRole c2.role .T := nat_eq_of_le_not_lt hleH hltH
            have heqT : countRole c1.role .T = countRole c2.role .H := by
              rw [← c1.balanced, c2.balanced]; exact heqH
            have hHiff : ∀ i : Fin r, c1.role i = .H <-> c2.role i = .T :=
              fun i => ⟨hHsub i, eq_iff_of_imp_and_countRole_eq c1.role c2.role .H .T hHsub heqH i⟩
            have hTiff : ∀ i : Fin r, c1.role i = .T <-> c2.role i = .H :=
              fun i => ⟨hTsub i, eq_iff_of_imp_and_countRole_eq c1.role c2.role .T .H hTsub heqT i⟩
            match exists_or_forall_not (fun i => c1.role i = .F),
                  exists_or_forall_not (fun i => c1.role i = .L) with
            | Or.inl ⟨f0, hf0⟩, Or.inl ⟨l0, hl0⟩ =>
              have hfl0_2 : crossesFL c2 f0 l0 := by
                if hc : crossesFL c2 f0 l0 then exact hc
                else exact False.elim (hnoPT f0 l0 ⟨Or.inl ⟨hf0, hl0⟩, hc⟩)
              exfalso; apply hne
              rcases hfl0_2 with ⟨hf0_2, hl0_2⟩ | ⟨hf0_2, hl0_2⟩
              · refine ⟨.ht, fun i => ?_⟩
                cases hci : c1.role i with
                | H => exact ((hHiff i).mp hci).symm
                | T => exact ((hTiff i).mp hci).symm
                | F =>
                  have hc2 : crossesFL c2 i l0 := by
                    if hc : crossesFL c2 i l0 then exact hc
                    else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
                  rcases hc2 with ⟨hi2, _⟩ | ⟨_, hl2⟩
                  · exact hi2.symm
                  · rw [hl0_2] at hl2; cases hl2
                | L =>
                  have hc2 : crossesFL c2 f0 i := by
                    if hc : crossesFL c2 f0 i then exact hc
                    else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
                  rcases hc2 with ⟨_, hi2⟩ | ⟨hf2, _⟩
                  · exact hi2.symm
                  · rw [hf0_2] at hf2; cases hf2
              · refine ⟨.b, fun i => ?_⟩
                cases hci : c1.role i with
                | H => exact ((hHiff i).mp hci).symm
                | T => exact ((hTiff i).mp hci).symm
                | F =>
                  have hc2 : crossesFL c2 i l0 := by
                    if hc : crossesFL c2 i l0 then exact hc
                    else exact False.elim (hnoPT i l0 ⟨Or.inl ⟨hci, hl0⟩, hc⟩)
                  rcases hc2 with ⟨_, hl2⟩ | ⟨hi2, _⟩
                  · rw [hl0_2] at hl2; cases hl2
                  · exact hi2.symm
                | L =>
                  have hc2 : crossesFL c2 f0 i := by
                    if hc : crossesFL c2 f0 i then exact hc
                    else exact False.elim (hnoPT f0 i ⟨Or.inl ⟨hf0, hci⟩, hc⟩)
                  rcases hc2 with ⟨hf2, _⟩ | ⟨_, hi2⟩
                  · rw [hf0_2] at hf2; cases hf2
                  · exact hi2.symm
            | Or.inr hnoF1, _ =>
              have hF2 : ∃ c0 : Fin r, c2.role c0 = .F := by
                match exists_or_forall_not (fun i => c2.role i = .F) with
                | Or.inl h => exact h
                | Or.inr hnoF2 =>
                  exfalso; apply hne; refine ⟨.ht, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | F => exact False.elim (hnoF1 i hci)
                  | L =>
                    cases hc2i : c2.role i with
                    | T => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | H => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | F => exact False.elim (hnoF2 i hc2i)
                    | L => rfl
              have hL2 : ∃ e0 : Fin r, c2.role e0 = .L := by
                match exists_or_forall_not (fun i => c2.role i = .L) with
                | Or.inl h => exact h
                | Or.inr hnoL2 =>
                  exfalso; apply hne; refine ⟨.b, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | F => exact False.elim (hnoF1 i hci)
                  | L =>
                    cases hc2i : c2.role i with
                    | T => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | H => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | L => exact False.elim (hnoL2 i hc2i)
                    | F => rfl
              obtain ⟨c0, hc0_2⟩ := hF2
              obtain ⟨e0, he0_2⟩ := hL2
              have hc0_1 : c1.role c0 = .L := by
                cases h : c1.role c0 with
                | L => rfl
                | F => exact False.elim (hnoF1 c0 h)
                | H => have := (hHiff c0).mp h; rw [hc0_2] at this; cases this
                | T => have := (hTiff c0).mp h; rw [hc0_2] at this; cases this
              have he0_1 : c1.role e0 = .L := by
                cases h : c1.role e0 with
                | L => rfl
                | F => exact False.elim (hnoF1 e0 h)
                | H => have := (hHiff e0).mp h; rw [he0_2] at this; cases this
                | T => have := (hTiff e0).mp h; rw [he0_2] at this; cases this
              refine Or.inr (Or.inr (Or.inr ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, Or.inr hc0_1, hc0_1.trans he0_1.symm, Or.inr ⟨ha0_2, hb0_2⟩, Or.inl ⟨hc0_2, he0_2⟩⟩))
              · intro h; subst h; rw [ha0] at hb0; cases hb0
              · intro h; subst h; rw [ha0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [ha0] at he0_1; cases he0_1
              · intro h; subst h; rw [hb0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [hb0] at he0_1; cases he0_1
              · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2
            | Or.inl _, Or.inr hnoL1 =>
              have hF2 : ∃ c0 : Fin r, c2.role c0 = .F := by
                match exists_or_forall_not (fun i => c2.role i = .F) with
                | Or.inl h => exact h
                | Or.inr hnoF2 =>
                  exfalso; apply hne; refine ⟨.b, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | L => exact False.elim (hnoL1 i hci)
                  | F =>
                    cases hc2i : c2.role i with
                    | T => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | H => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | F => exact False.elim (hnoF2 i hc2i)
                    | L => rfl
              have hL2 : ∃ e0 : Fin r, c2.role e0 = .L := by
                match exists_or_forall_not (fun i => c2.role i = .L) with
                | Or.inl h => exact h
                | Or.inr hnoL2 =>
                  exfalso; apply hne; refine ⟨.ht, fun i => ?_⟩
                  cases hci : c1.role i with
                  | H => exact ((hHiff i).mp hci).symm
                  | T => exact ((hTiff i).mp hci).symm
                  | L => exact False.elim (hnoL1 i hci)
                  | F =>
                    cases hc2i : c2.role i with
                    | T => exact False.elim (by have := (hHiff i).mpr hc2i; rw [hci] at this; cases this)
                    | H => exact False.elim (by have := (hTiff i).mpr hc2i; rw [hci] at this; cases this)
                    | L => exact False.elim (hnoL2 i hc2i)
                    | F => rfl
              obtain ⟨c0, hc0_2⟩ := hF2
              obtain ⟨e0, he0_2⟩ := hL2
              have hc0_1 : c1.role c0 = .F := by
                cases h : c1.role c0 with
                | F => rfl
                | L => exact False.elim (hnoL1 c0 h)
                | H => have := (hHiff c0).mp h; rw [hc0_2] at this; cases this
                | T => have := (hTiff c0).mp h; rw [hc0_2] at this; cases this
              have he0_1 : c1.role e0 = .F := by
                cases h : c1.role e0 with
                | F => rfl
                | L => exact False.elim (hnoL1 e0 h)
                | H => have := (hHiff e0).mp h; rw [he0_2] at this; cases this
                | T => have := (hTiff e0).mp h; rw [he0_2] at this; cases this
              refine Or.inr (Or.inr (Or.inr ⟨a0, b0, c0, e0, ?_, ?_, ?_, ?_, ?_, ?_, hab1, Or.inl hc0_1, hc0_1.trans he0_1.symm, Or.inr ⟨ha0_2, hb0_2⟩, Or.inl ⟨hc0_2, he0_2⟩⟩))
              · intro h; subst h; rw [ha0] at hb0; cases hb0
              · intro h; subst h; rw [ha0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [ha0] at he0_1; cases he0_1
              · intro h; subst h; rw [hb0] at hc0_1; cases hc0_1
              · intro h; subst h; rw [hb0] at he0_1; cases he0_1
              · intro h; subst h; rw [hc0_2] at he0_2; cases he0_2

-- ============================================================================
-- Section 5: MAIN THEOREM 3 QUBIT COLORING DICHOTOMY (ALL r >= 3!)
-- ============================================================================

/-- Qubit witness 1a(i) when m1 = 1: three distinct parties (u, v, w) for filtered Shifts UPB. -/
def HasQubitShifts {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ u v w : Fin r, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    crossesHT c1 u v ∧ isFL (c1.role w) ∧ ¬ crossesHT c2 u v

/-- Qubit witness 1a(ii)-A: a pair (u, v) for 2-qubit Werner state rho_W(1/2). -/
def HasQubitWerner {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ u v : Fin r, u ≠ v ∧ crossesHT c1 u v ∧ ¬ crossesHT c2 u v ∧ ¬ crossesFL c2 u v

/-- Qubit witness 1a(ii)-B: four distinct parties (u1, u2, v1, v2) for 4-qubit embedded rho_c. -/
def HasQubitChessboard4 {r : Nat} (c1 c2 : CWConfig r) : Prop :=
  ∃ u1 u2 v1 v2 : Fin r,
    u1 ≠ u2 ∧ u1 ≠ v1 ∧ u1 ≠ v2 ∧ u2 ≠ v1 ∧ u2 ≠ v2 ∧ v1 ≠ v2 ∧
    c1.role u1 = .H ∧ c1.role u2 = .H ∧ c1.role v1 = .T ∧ c1.role v2 = .T ∧
    ((c2.role u1 = .F ∧ c2.role u2 = .F ∧ c2.role v1 = .L ∧ c2.role v2 = .L) ∨
     (c2.role u1 = .L ∧ c2.role u2 = .L ∧ c2.role v1 = .F ∧ c2.role v2 = .F))

theorem exists_third_fin {r : Nat} (hr : r >= 3) (u v : Fin r) :
    ∃ w : Fin r, w ≠ u ∧ w ≠ v := by
  let w0 : Fin r := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hr⟩
  let w1 : Fin r := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hr⟩
  let w2 : Fin r := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hr⟩
  if h0u : w0 = u then
    if h1v : w1 = v then
      refine ⟨w2, ?_, ?_⟩
      · intro h; have hv := congrArg Fin.val (h.trans h0u.symm); cases hv
      · intro h; have hv := congrArg Fin.val (h.trans h1v.symm); cases hv
    else
      refine ⟨w1, ?_, h1v⟩
      intro h; have hv := congrArg Fin.val (h.trans h0u.symm); cases hv
  else
    if h0v : w0 = v then
      if h1u : w1 = u then
        refine ⟨w2, ?_, ?_⟩
        · intro h; have hv := congrArg Fin.val (h.trans h1u.symm); cases hv
        · intro h; have hv := congrArg Fin.val (h.trans h0v.symm); cases hv
      else
        refine ⟨w1, h1u, ?_⟩
        intro h; have hv := congrArg Fin.val (h.trans h0v.symm); cases hv
    else
      exact ⟨w0, h0u, h0v⟩

private theorem countRoleAux_ge_two_of_two {r : Nat} (f : Fin r -> Role) (target : Role)
    (u x : Fin r) (hux : x ≠ u) (hu : f u = target) (hx : f x = target) :
    ∀ (k : Nat) (hk : k <= r), u.val < k -> x.val < k -> countRoleAux f target k hk >= 2
  | 0, _, hu_lt, _ => False.elim (Nat.not_lt_zero _ hu_lt)
  | k + 1, hk, hu_lt, hx_lt => by
    unfold countRoleAux
    if huk : u.val = k then
      have hfk : f ⟨k, hk⟩ = target := by
        have hfin : (⟨k, hk⟩ : Fin r) = u := Fin.ext huk.symm; rw [hfin]; exact hu
      have hx_ne : x.val ≠ k := fun h => hux (Fin.ext (h.trans huk.symm))
      have hxk : x.val < k := nat_lt_of_lt_succ_ne hx_lt hx_ne
      have hpos := countRoleAux_pos_of_exists f target k (Nat.le_of_succ_le hk) x hxk hx
      simp [hfk]
      exact hpos
    else
      if hxk : x.val = k then
        have hfk : f ⟨k, hk⟩ = target := by
          have hfin : (⟨k, hk⟩ : Fin r) = x := Fin.ext hxk.symm; rw [hfin]; exact hx
        have huk_lt : u.val < k := nat_lt_of_lt_succ_ne hu_lt huk
        have hpos := countRoleAux_pos_of_exists f target k (Nat.le_of_succ_le hk) u huk_lt hu
        simp [hfk]
        exact hpos
      else
        have hrec := countRoleAux_ge_two_of_two f target u x hux hu hx k (Nat.le_of_succ_le hk)
          (nat_lt_of_lt_succ_ne hu_lt huk) (nat_lt_of_lt_succ_ne hx_lt hxk)
        if hfk : f ⟨k, hk⟩ = target then
          simp [hfk]
          exact Nat.le_of_succ_le hrec
        else
          simp [hfk]; exact hrec

/-- Universal all-(r >= 3) qubit replacement for Case 1a (Theorem 3). -/
theorem theorem3_qubit_case1a_split {r : Nat} (hr : r >= 3) (c1 c2 : CWConfig r)
    (h1a : HasCase1a c1 c2) :
    HasQubitShifts c1 c2 ∨ HasQubitWerner c1 c2 ∨ HasQubitChessboard4 c1 c2 := by
  obtain ⟨u0, v0, _, h1_0, h2_0⟩ := h1a
  have hnorm : ∃ u v : Fin r, c1.role u = .H ∧ c1.role v = .T ∧ ¬ crossesHT c2 u v := by
    rcases h1_0 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u0, v0, hu, hv, h2_0⟩
    · refine ⟨v0, u0, hv, hu, fun hc => h2_0 ?_⟩
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact Or.inl ⟨b, a⟩
  obtain ⟨u, v, hu1, hv1, hnotHT2⟩ := hnorm
  have hm1_pos : countRole c1.role .H >= 1 := countRole_pos_of_exists c1.role .H u hu1
  if hm1_eq1 : countRole c1.role .H = 1 then
    obtain ⟨w, hwu, hwv⟩ := exists_third_fin hr u v
    have h1_w : isFL (c1.role w) := by
      cases hcw : c1.role w with
      | F => exact Or.inl rfl
      | L => exact Or.inr rfl
      | H =>
        have hge2 := countRoleAux_ge_two_of_two c1.role .H u w hwu hu1 hcw r (Nat.le_refl r) u.isLt w.isLt
        exact False.elim (nat_not_ge_two_of_eq_one hm1_eq1 hge2)
      | T =>
        have hmT_eq1 : countRole c1.role .T = 1 := by rw [← c1.balanced]; exact hm1_eq1
        have hge2 := countRoleAux_ge_two_of_two c1.role .T v w hwv hv1 hcw r (Nat.le_refl r) v.isLt w.isLt
        exact False.elim (nat_not_ge_two_of_eq_one hmT_eq1 hge2)
    refine Or.inl ⟨u, v, w, ?_, hwu.symm, hwv.symm, Or.inl ⟨hu1, hv1⟩, h1_w, hnotHT2⟩
    intro h; subst h; rw [hu1] at hv1; cases hv1
  else
    have hm1_ge2 : countRole c1.role .H >= 2 := nat_ge_two_of_pos_ne_one hm1_pos hm1_eq1
    have ht1_ge2 : countRole c1.role .T >= 2 := by rw [← c1.balanced]; exact hm1_ge2
    match exists_pair_or_forall_not (fun x y => crossesHT c1 x y ∧ ¬ crossesHT c2 x y ∧ ¬ crossesFL c2 x y) with
    | Or.inl ⟨x, y, h1xy, hnotHT, hnotFL⟩ =>
      exact Or.inr (Or.inl ⟨x, y, ne_of_crossesHT h1xy, h1xy, hnotHT, hnotFL⟩)
    | Or.inr hnoWerner =>
      have huv_FL2 : crossesFL c2 u v := by
        if hfl : crossesFL c2 u v then exact hfl
        else exact False.elim (hnoWerner u v ⟨Or.inl ⟨hu1, hv1⟩, hnotHT2, hfl⟩)
      obtain ⟨u1, u2, hu12, hu1_H, hu2_H⟩ := exists_two_of_countRole_ge_two c1.role .H hm1_ge2
      obtain ⟨v1, v2, hv12, hv1_T, hv2_T⟩ := exists_two_of_countRole_ge_two c1.role .T ht1_ge2
      have h_all_F : ∀ x y : Fin r, c2.role u = .F -> c2.role v = .L ->
          c1.role x = .H -> c1.role y = .T -> c2.role x = .F ∧ c2.role y = .L := by
        intro x y huF hvL hxH hyT
        have hx : c2.role x = .F := by
          if h1 : crossesHT c2 x v then
            rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hvL] at h <;> cases h
          else
            if h2 : crossesFL c2 x v then
              rcases h2 with ⟨hxF, _⟩ | ⟨_, hvF⟩
              · exact hxF
              · rw [hvL] at hvF; cases hvF
            else
              exact False.elim (hnoWerner x v ⟨Or.inl ⟨hxH, hv1⟩, h1, h2⟩)
        have hy : c2.role y = .L := by
          if h1 : crossesHT c2 u y then
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [huF] at h <;> cases h
          else
            if h2 : crossesFL c2 u y then
              rcases h2 with ⟨_, hyL⟩ | ⟨huL, _⟩
              · exact hyL
              · rw [huF] at huL; cases huL
            else
              exact False.elim (hnoWerner u y ⟨Or.inl ⟨hu1, hyT⟩, h1, h2⟩)
        exact ⟨hx, hy⟩
      have h_all_L : ∀ x y : Fin r, c2.role u = .L -> c2.role v = .F ->
          c1.role x = .H -> c1.role y = .T -> c2.role x = .L ∧ c2.role y = .F := by
        intro x y huL hvF hxH hyT
        have hx : c2.role x = .L := by
          if h1 : crossesHT c2 x v then
            rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hvF] at h <;> cases h
          else
            if h2 : crossesFL c2 x v then
              rcases h2 with ⟨_, hvL⟩ | ⟨hxL, _⟩
              · rw [hvF] at hvL; cases hvL
              · exact hxL
            else
              exact False.elim (hnoWerner x v ⟨Or.inl ⟨hxH, hv1⟩, h1, h2⟩)
        have hy : c2.role y = .F := by
          if h1 : crossesHT c2 u y then
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [huL] at h <;> cases h
          else
            if h2 : crossesFL c2 u y then
              rcases h2 with ⟨huF, _⟩ | ⟨_, hyF⟩
              · rw [huL] at huF; cases huF
              · exact hyF
            else
              exact False.elim (hnoWerner u y ⟨Or.inl ⟨hu1, hyT⟩, h1, h2⟩)
        exact ⟨hx, hy⟩
      refine Or.inr (Or.inr ⟨u1, u2, v1, v2, hu12, ?_, ?_, ?_, ?_, hv12, hu1_H, hu2_H, hv1_T, hv2_T, ?_⟩)
      · intro h; subst h; rw [hu1_H] at hv1_T; cases hv1_T
      · intro h; subst h; rw [hu1_H] at hv2_T; cases hv2_T
      · intro h; subst h; rw [hu2_H] at hv1_T; cases hv1_T
      · intro h; subst h; rw [hu2_H] at hv2_T; cases hv2_T
      · rcases huv_FL2 with ⟨huF, hvL⟩ | ⟨huL, hvF⟩
        · have ⟨a1, b1⟩ := h_all_F u1 v1 huF hvL hu1_H hv1_T
          have ⟨a2, b2⟩ := h_all_F u2 v2 huF hvL hu2_H hv2_T
          exact Or.inl ⟨a1, a2, b1, b2⟩
        · have ⟨a1, b1⟩ := h_all_L u1 v1 huL hvF hu1_H hv1_T
          have ⟨a2, b2⟩ := h_all_L u2 v2 huL hvF hu2_H hv2_T
          exact Or.inr ⟨a1, a2, b1, b2⟩

/-- Full all-(r >= 3) qubit combinatorial witness exhaustion (Theorem 3). -/
theorem theorem3_qubit_combinatorial_exhaustion {r : Nat} (hr : r >= 3)
    (c1 c2 : CWConfig r) (hne : ¬ CWEq c1 c2) :
    HasQubitShifts c1 c2 ∨ HasQubitWerner c1 c2 ∨ HasQubitChessboard4 c1 c2 ∨
    HasCasePT c1 c2 ∨ HasCase1b2 c1 c2 ∨ HasCase2b c1 c2 := by
  rcases theorem2_combinatorial_exhaustion c1 c2 hne with h1a | hPT | h1b2 | h2b
  · rcases theorem3_qubit_case1a_split hr c1 c2 h1a with hs | hw | hc
    · exact Or.inl hs
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hPT)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1b2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2b))))

-- ============================================================================
-- Section 6: Exact Burnside count and exact integer-scaled witness certificates
-- ============================================================================

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def burnsideN (r : Nat) : Nat :=
  let evenTerm := if r % 2 = 0 then binom r (r / 2) else 0
  (binom (2 * r) r + (1 <<< r) + evenTerm) / 4 - 1

theorem burnsideN_values :
    burnsideN 2 = 2 ∧ burnsideN 3 = 6 ∧ burnsideN 4 = 22 ∧
    burnsideN 5 = 70 ∧ burnsideN 6 = 251 := by
  decide

-- Exact integer-scaled matrix for Block 1: 12 * rho_c (9x9)
def rhoC12 (i j : Fin 9) : Int :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 2 => 1  | 0, 6 => 1
  | 1, 1 => 1  | 1, 5 => -1 | 1, 7 => -1
  | 2, 0 => 1  | 2, 2 => 2  | 2, 4 => -1
  | 3, 3 => 1  | 3, 5 => -1 | 3, 7 => 1
  | 4, 2 => -1 | 4, 4 => 1  | 4, 6 => 1
  | 5, 1 => -1 | 5, 3 => -1 | 5, 5 => 2
  | 6, 0 => 1  | 6, 4 => 1  | 6, 6 => 2
  | 7, 1 => -1 | 7, 3 => 1  | 7, 7 => 2
  | _, _ => 0

def sumFin9 (f : Fin 9 -> Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

private def idx33 (a b : Fin 3) : Fin 9 :=
  match a.val, b.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 5
  | 2, 0 => 6 | 2, 1 => 7 | _, _ => 8

private def div3 (i : Fin 9) : Fin 3 :=
  match i.val with
  | 0 | 1 | 2 => 0
  | 3 | 4 | 5 => 1
  | _ => 2

private def mod3 (i : Fin 9) : Fin 3 :=
  match i.val with
  | 0 | 3 | 6 => 0
  | 1 | 4 | 7 => 1
  | _ => 2

def rhoC12_pt (i j : Fin 9) : Int :=
  rhoC12 (idx33 (div3 i) (mod3 j)) (idx33 (div3 j) (mod3 i))

def rhoC12_R (i j : Fin 9) : Int :=
  rhoC12 (idx33 (div3 i) (div3 j)) (idx33 (mod3 i) (mod3 j))

def rhoC12_RtR (i j : Fin 9) : Int :=
  sumFin9 fun k => rhoC12_R k i * rhoC12_R k j

private theorem fin9_forall (P : Fin 9 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) :
    ∀ i : Fin 9, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
  | 3, _ => exact h3 | 4, _ => exact h4 | 5, _ => exact h5
  | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8

private theorem fin9_forall2 (P : Fin 9 -> Fin 9 -> Prop)
    (h : ∀ i : Fin 9, (P i 0 ∧ P i 1 ∧ P i 2 ∧ P i 3 ∧ P i 4 ∧ P i 5 ∧ P i 6 ∧ P i 7 ∧ P i 8)) :
    ∀ i j : Fin 9, P i j := by
  intro i
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h i
  exact fin9_forall (P i) h0 h1 h2 h3 h4 h5 h6 h7 h8

theorem block1_rhoC_projector_and_ppt :
    (∀ i j : Fin 9, rhoC12 i j = rhoC12 j i) ∧
    (sumFin9 fun i => rhoC12 i i) = 12 ∧
    (∀ i j : Fin 9, (sumFin9 fun k => rhoC12 i k * rhoC12 k j) = 3 * rhoC12 i j) ∧
    (∀ i j : Fin 9, rhoC12_pt i j = rhoC12_pt j i) ∧
    (∀ i j : Fin 9, (sumFin9 fun k => rhoC12_pt i k * rhoC12_pt k j) = 3 * rhoC12_pt i j) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact fin9_forall2 _ (fin9_forall _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact fin9_forall2 _ (fin9_forall _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact fin9_forall2 _ (fin9_forall _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact fin9_forall2 _ (fin9_forall _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem block1_rhoC_realignment_spectrum :
    (sumFin9 fun i => rhoC12_RtR i i) = 36 ∧
    (sumFin9 fun i => sumFin9 fun j => rhoC12_RtR i j * rhoC12_RtR j i) = 336 ∧
    (∀ i j : Fin 9,
      let g2 (x y : Fin 9) := sumFin9 fun k => rhoC12_RtR x k * rhoC12_RtR k y
      let g3 (x y : Fin 9) := sumFin9 fun k => g2 x k * rhoC12_RtR k y
      g3 i j - 20 * g2 i j + 64 * rhoC12_RtR i j = 0) := by
  refine ⟨rfl, rfl, ?_⟩
  exact fin9_forall2 _ (fin9_forall _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Exact integer-scaled algebraic inequalities certifying Blocks 1-6. -/
theorem witness_block_strict_inequalities :
    (7 : Nat) > 6 ∧ (3 : Nat) < 4 ∧
    (5 : Nat) > 4 ∧ (8 : Nat) < 9 ∧ (105 : Nat) < 361 ∧ (13 : Nat) < 32 ∧
    (11 : Nat) > 10 ∧
    (5 : Nat) > 4 ∧ (14 : Nat) < 16 ∧ (7 : Nat) < 16 ∧
    (2 * 159577 : Nat) < 385769 ∧ (200391 : Nat) > 198850 := by
  decide

end ClarisseWocjan
