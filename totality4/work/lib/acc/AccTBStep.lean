/-
  lib/acc/AccTBStep.lean — T46 shared library, P vs NP cell 5' (round 1007, W66small ladder TB5a).
  **The step of Tardos-Barrington Lemma 3 over F_3** (Comput. Complexity 7 (1998), original checked; set sizes
  coarsened). For cube polynomials P 0, ..., P (T-1) over F_3 in m variables of degree <= s, all zero at the origin:
  either m <= 2sT, or some point q other than the origin is a common zero (tb_step). The dichotomy is decided by a
  finite search over the cube (exC, exC_t, exC_f with cut); when the search fails, the product of the factors
  1 - (P e)^2 (fac, prod_deg, ev_prod_one, ev_prod_zero) is the origin indicator of degree <= 2sT, and
  AccWeakOr.delta_deg bounds m. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccInterp
import lib.acc.AccFanin1
namespace LibAccTBStep
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccWeakOr (allF allF_congr allF_spec delta_deg)
open LibAccInterp (setAt setAt_lt)

/-- Is there a point q (coordinates below m) with g q = true? -/
def exC (g : (Nat → Bool) → Bool) : Nat → Bool
  | 0 => g (fun _ => false)
  | m + 1 => exC (fun q => g (setAt q m false)) m || exC (fun q => g (setAt q m true)) m

theorem exC_t : ∀ m (g : (Nat → Bool) → Bool), exC g m = true → ∃ q, g q = true
  | 0, _, h => ⟨_, h⟩
  | m + 1, g, h => by
    cases e : exC (fun q => g (setAt q m false)) m
    · have h' : exC (fun q => g (setAt q m true)) m = true := by
        have h2 : (exC (fun q => g (setAt q m false)) m || exC (fun q => g (setAt q m true)) m) = true := h
        rw [e] at h2; exact h2
      obtain ⟨q, hq⟩ := exC_t m _ h'
      exact ⟨_, hq⟩
    · obtain ⟨q, hq⟩ := exC_t m _ e
      exact ⟨_, hq⟩

/-- The point q cut to its first m coordinates. -/
def cut (q : Nat → Bool) (m : Nat) : Nat → Bool := fun j => cond (Nat.blt j m) (q j) false

theorem exC_f : ∀ m (g : (Nat → Bool) → Bool), (∀ q q', (∀ j, q j = q' j) → g q = g q') →
    exC g m = false → ∀ q, g (cut q m) = false
  | 0, g, hg, h, q => by
    rw [hg (cut q 0) (fun _ => false) (fun j => rfl)]; exact h
  | m + 1, g, hg, h, q => by
    have h2 : (exC (fun q => g (setAt q m false)) m || exC (fun q => g (setAt q m true)) m) = false := h
    have hl : exC (fun q => g (setAt q m false)) m = false := by
      cases e : exC (fun q => g (setAt q m false)) m
      · rfl
      · rw [e] at h2; exact absurd h2 (fun q => Bool.noConfusion q)
    have hr : exC (fun q => g (setAt q m true)) m = false := by rw [hl] at h2; exact h2
    have key : ∀ b, exC (fun q => g (setAt q m b)) m = false → q m = b → g (cut q (m + 1)) = false := fun b hb hqb => by
      have := exC_f m (fun q => g (setAt q m b))
        (fun q q' hq => hg _ _ (fun j => by
          show cond (Nat.beq j m) b (q j) = cond (Nat.beq j m) b (q' j)
          rw [hq j])) hb q
      rw [← this]
      apply hg
      intro j
      show cond (Nat.blt j (m + 1)) (q j) false = cond (Nat.beq j m) b (cond (Nat.blt j m) (q j) false)
      cases e : Nat.beq j m
      · have hne : j ≠ m := fun q' => by rw [q', LibMod.beq_self] at e; exact Bool.noConfusion e
        cases e2 : Nat.blt j m
        · have hjm : ¬ j < m := fun hl => by rw [LibAccFanin1.blt_t hl] at e2; exact Bool.noConfusion e2
          have hj1 : ¬ j < m + 1 := fun hl => hjm (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl) hne)
          rw [LibAccFanin1.blt_f (Nat.le_of_not_lt hj1)]; rfl
        · have hjm : j < m := Nat.le_of_ble_eq_true e2
          rw [LibAccFanin1.blt_t (Nat.lt_succ_of_lt hjm)]; rfl
      · rw [Nat.eq_of_beq_eq_true e, LibAccFanin1.blt_t (Nat.lt_succ_self m), hqb]; rfl
    cases hq : q m
    · exact key false hl hq
    · exact key true hr hq

theorem cut_eq (q : Nat → Bool) (m : Nat) : ∀ j, j < m → cut q m j = q j := fun j hj => by
  show cond (Nat.blt j m) (q j) false = q j
  rw [LibAccFanin1.blt_t hj]; rfl

def K3 : CRing (ZN 2) := znR 2

/-- All of the values ev (P e) q, e < T, are zero. -/
def allZ (m : Nat) (P : Nat → Sq (ZN 2) m) (q : Nat → Bool) : Nat → Bool
  | 0 => true
  | T + 1 => allZ m P q T && LibAccALMSol.dz3 (ev K3 m (P T) q)

/-- The product over e < T of the factors 1 - (P e)^2. -/
def fac (m : Nat) (P : Nat → Sq (ZN 2) m) (e : Nat) : Sq (ZN 2) m :=
  (sq1R K3 m).add (sq1R K3 m).one ((sq1R K3 m).neg ((sq1R K3 m).mul (P e) (P e)))

theorem fac_deg (m s : Nat) (P : Nat → Sq (ZN 2) m) (e : Nat) (h : degLe K3 m (P e) s) : degLe K3 m (fac m P e) (s + s) := by
  show degLe K3 m ((sq1R K3 m).add (sq1R K3 m).one ((sq1R K3 m).neg ((sq1R K3 m).mul (P e) (P e)))) (s + s)
  rw [LibAccTopDeg.add_eq, LibAccALMTop.neg_eq, LibAccALMTop.one_eq]
  exact LibAccTopDeg.degLe_add K3 m _ _ (s + s)
    (LibAccTopDeg.degLe_mono K3 m _ 0 (s + s) (LibAccALMTop.degLe_cst K3 _ m) (Nat.zero_le _))
    (LibAccALMTop.degLe_neg K3 m _ (s + s) (LibAccTopDeg.degLe_mul1 K3 m (P e) (P e) s s h h))

theorem ev_fac (m : Nat) (P : Nat → Sq (ZN 2) m) (e : Nat) (q : Nat → Bool) :
    ev K3 m (fac m P e) q = K3.add K3.one (K3.neg (K3.mul (ev K3 m (P e) q) (ev K3 m (P e) q))) := by
  show ev K3 m ((sq1R K3 m).add (sq1R K3 m).one ((sq1R K3 m).neg ((sq1R K3 m).mul (P e) (P e)))) q = _
  rw [LibAccCube1.ev_add, LibAccALMSol.ev_one, LibAccALMSol.ev_neg, LibAccCube1.ev_mul]

theorem prod_deg (m s : Nat) (P : Nat → Sq (ZN 2) m) (h : ∀ e, degLe K3 m (P e) s) :
    ∀ T, degLe K3 m (LibAccALMTop.prod1 K3 m (fac m P) T) (T * (s + s))
  | 0 => LibAccTopDeg.degLe_mono K3 m _ 0 _ (by
      show degLe K3 m (sq1R K3 m).one 0
      rw [LibAccALMTop.one_eq]; exact LibAccALMTop.degLe_cst K3 _ m) (Nat.zero_le _)
  | T + 1 => by
    have e : (T + 1) * (s + s) = T * (s + s) + (s + s) := Nat.succ_mul T (s + s)
    rw [e]
    exact LibAccTopDeg.degLe_mul1 K3 m _ _ _ _ (prod_deg m s P h T) (fac_deg m s P T (h T))

theorem ev_prod_one (m : Nat) (P : Nat → Sq (ZN 2) m) (q : Nat → Bool) :
    ∀ T, allZ m P q T = true → ev K3 m (LibAccALMTop.prod1 K3 m (fac m P) T) q = K3.one
  | 0, _ => LibAccALMSol.ev_one K3 m q
  | T + 1, h => by
    have h' : (allZ m P q T && LibAccALMSol.dz3 (ev K3 m (P T) q)) = true := h
    have a1 : allZ m P q T = true := by
      cases e : allZ m P q T
      · rw [e] at h'; exact absurd h' (fun q => Bool.noConfusion q)
      · rfl
    rw [a1] at h'
    have z := LibAccALMSol.dz3_t _ h'
    show ev K3 m ((sq1R K3 m).mul (LibAccALMTop.prod1 K3 m (fac m P) T) (fac m P T)) q = K3.one
    rw [LibAccCube1.ev_mul, ev_prod_one m P q T a1, ev_fac, z]
    show (znR 2).mul (znR 2).one ((znR 2).add (znR 2).one ((znR 2).neg ((znR 2).mul (znR 2).zero (znR 2).zero))) = (znR 2).one
    lib_ring

theorem ev_prod_zero (m : Nat) (P : Nat → Sq (ZN 2) m) (q : Nat → Bool) :
    ∀ T, allZ m P q T = false → ev K3 m (LibAccALMTop.prod1 K3 m (fac m P) T) q = K3.zero
  | 0, h => absurd h (fun q => Bool.noConfusion q)
  | T + 1, h => by
    show ev K3 m ((sq1R K3 m).mul (LibAccALMTop.prod1 K3 m (fac m P) T) (fac m P T)) q = K3.zero
    rw [LibAccCube1.ev_mul]
    cases a : allZ m P q T
    · rw [ev_prod_zero m P q T a]; show (znR 2).mul (znR 2).zero _ = (znR 2).zero; lib_ring
    · have h' : (allZ m P q T && LibAccALMSol.dz3 (ev K3 m (P T) q)) = false := h
      rw [a] at h'
      have nz := LibAccALMSol.dz3_f _ h'
      rw [ev_fac]
      cases hz : LibAccALMSol.dz3 ((znR 2).add (znR 2).one ((znR 2).neg ((znR 2).mul (ev K3 m (P T) q) (ev K3 m (P T) q))))
      · exact absurd (LibAccALMSol.f3_sq _ (LibAccALMSol.dz3_f _ hz)) nz
      · show (znR 2).mul _ ((znR 2).add (znR 2).one ((znR 2).neg ((znR 2).mul (ev K3 m (P T) q) (ev K3 m (P T) q)))) = (znR 2).zero
        rw [LibAccALMSol.dz3_t _ hz]; lib_ring

theorem allZ_le (m : Nat) (P : Nat → Sq (ZN 2) m) (q : Nat → Bool) : ∀ T, allZ m P q T = true →
    ∀ T', T' ≤ T → allZ m P q T' = true
  | 0, h, T', hT => by rw [Nat.le_antisymm hT (Nat.zero_le _)]; exact h
  | T + 1, h, T', hT => by
    match Nat.lt_or_ge T' (T + 1) with
    | .inl hl =>
      have z' : allZ m P q T = true := by
        have h2 : (allZ m P q T && LibAccALMSol.dz3 (ev K3 m (P T) q)) = true := h
        cases e : allZ m P q T
        · rw [e] at h2; exact absurd h2 (fun q => Bool.noConfusion q)
        · rfl
      exact allZ_le m P q T z' T' (Nat.le_of_lt_succ hl)
    | .inr hg => rw [Nat.le_antisymm hT hg]; exact h

/-- **The step of Tardos-Barrington Lemma 3 over F_3.** Let P 0, ..., P (T-1) be cube polynomials over F_3 in m
    variables of degree at most s, all zero at the origin. Then either m <= 2sT, or there is a point q other than
    the origin where all of them vanish. (Decided by the finite search exC; if no such point exists, the product of
    the factors 1 - (P e)^2 is the origin indicator, of degree <= 2sT, and delta_deg applies.) -/
theorem tb_step (m s T : Nat) (P : Nat → Sq (ZN 2) m) (hdeg : ∀ e, degLe K3 m (P e) s)
    (h0 : ∀ e, e < T → ev K3 m (P e) (fun _ => false) = K3.zero) :
    m ≤ T * (s + s) ∨ ∃ q, allF q m = false ∧ ∀ e, e < T → ev K3 m (P e) q = K3.zero := by
  let g : (Nat → Bool) → Bool := fun q => !allF q m && allZ m P q T
  have hg : ∀ q q', (∀ j, q j = q' j) → g q = g q' := fun q q' hq => by
    have e1 : allF q m = allF q' m := allF_congr q q' m (fun j _ => hq j)
    have e2 : ∀ T', allZ m P q T' = allZ m P q' T' := fun T' => by
      induction T' with
      | zero => rfl
      | succ T' ih =>
        show (allZ m P q T' && LibAccALMSol.dz3 (ev K3 m (P T') q)) = (allZ m P q' T' && LibAccALMSol.dz3 (ev K3 m (P T') q'))
        rw [ih, LibAccCube1.ev_congr K3 m (P T') q q' (fun j _ => hq j)]
    show (!allF q m && allZ m P q T) = (!allF q' m && allZ m P q' T)
    rw [e1, e2]
  cases hx : exC g m
  · left
    apply delta_deg K3 (fun e => Nat.noConfusion (congrArg (fun x : ZN 2 => x.val) e)) m _ _ (prod_deg m s P hdeg T)
    intro q
    have hc := exC_f m g hg hx q
    have ec : ev K3 m (LibAccALMTop.prod1 K3 m (fac m P) T) q = ev K3 m (LibAccALMTop.prod1 K3 m (fac m P) T) (cut q m) :=
      LibAccCube1.ev_congr K3 m _ q (cut q m) (fun j hj => (cut_eq q m j hj).symm)
    have fc : allF q m = allF (cut q m) m := allF_congr q (cut q m) m (fun j hj => (cut_eq q m j hj).symm)
    rw [ec, fc]
    cases ha : allF (cut q m) m
    · have hz : allZ m P (cut q m) T = false := by
        have h2 : (!allF (cut q m) m && allZ m P (cut q m) T) = false := hc
        rw [ha] at h2; exact h2
      exact ev_prod_zero m P (cut q m) T hz
    · apply ev_prod_one
      have z : ∀ T', T' ≤ T → allZ m P (cut q m) T' = true := fun T' => by
        induction T' with
        | zero => intro _; rfl
        | succ T' ih =>
          intro hT
          show (allZ m P (cut q m) T' && LibAccALMSol.dz3 (ev K3 m (P T') (cut q m))) = true
          rw [ih (Nat.le_of_succ_le hT),
            LibAccCube1.ev_congr K3 m (P T') (cut q m) (fun _ => false) (allF_spec (cut q m) m ha),
            h0 T' (Nat.lt_of_succ_le hT)]
          rfl
      exact z T (Nat.le_refl T)
  · right
    obtain ⟨q, hq⟩ := exC_t m g hx
    have hq' : (!allF q m && allZ m P q T) = true := hq
    have a1 : allF q m = false := by
      cases e : allF q m
      · rfl
      · rw [e] at hq'; exact absurd hq' (fun q => Bool.noConfusion q)
    rw [a1] at hq'
    have z : allZ m P q T = true := hq'
    refine ⟨q, a1, fun e he => ?_⟩
    have h2 : (allZ m P q e && LibAccALMSol.dz3 (ev K3 m (P e) q)) = true := allZ_le m P q T z (e + 1) he
    cases e2 : LibAccALMSol.dz3 (ev K3 m (P e) q)
    · rw [e2, Bool.and_false] at h2; exact absurd h2 (fun q => Bool.noConfusion q)
    · exact LibAccALMSol.dz3_t _ e2

end LibAccTBStep

#print axioms LibAccTBStep.exC
#print axioms LibAccTBStep.exC_t
#print axioms LibAccTBStep.cut
#print axioms LibAccTBStep.exC_f
#print axioms LibAccTBStep.cut_eq
#print axioms LibAccTBStep.K3
#print axioms LibAccTBStep.allZ
#print axioms LibAccTBStep.fac
#print axioms LibAccTBStep.fac_deg
#print axioms LibAccTBStep.ev_fac
#print axioms LibAccTBStep.prod_deg
#print axioms LibAccTBStep.ev_prod_one
#print axioms LibAccTBStep.ev_prod_zero
#print axioms LibAccTBStep.allZ_le
#print axioms LibAccTBStep.tb_step
