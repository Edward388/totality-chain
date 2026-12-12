/-
  ym/WilsonTuranF — T45, G51: the truncated SU(2) Wilson weight has log-concave a_n = c_n/(n+1), for every t ≥ 0 and
  every truncation Kk (field part). With α(m,k) = 1/(k!(m+k+1)!) and A_m = Σ_{k<Kk} α(m,k) t^{m+2k} (so that
  SU2CharExp.cS t m Kk = (m+1) A_m, WilsonBallot), the Cauchy-product coefficients of A_{n+1}² and A_n A_{n+2} in y = t²,
  multiplied by T!(T+2ν+2)! (ν = n+1), are the truncated Turán kernels of WilsonTuran; anti_turan compares them.
  Lean 4 core only, no axioms.
-/
import ym.WilsonTuran
import ym.WilsonBallot
import ym.LC0
import ym.GridQ
import ym.SU2Wilson2D
import ym.SecondRing

namespace WilsonTuranF

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R)

/-- ch is LibBinom.C -/
theorem ch_C : ∀ n k, ch n k = LibBinom.C n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => rfl
  | n + 1, k + 1 => by
    show ch n k + ch n (k + 1) = LibBinom.C n k + LibBinom.C n (k + 1)
    rw [ch_C n k, ch_C n (k + 1)]

/-- Nat anti-diagonal sum cast -/
theorem cast_anti : ∀ T (g : Nat → Nat → Nat), cN K (WilsonTuran.antiN g T) = anti K (fun j k => cN K (g j k)) T
  | 0, g => rfl
  | T + 1, g => by
    show cN K (g 0 (T + 1) + WilsonTuran.antiN (fun j k => g (j + 1) k) T) = K.add (cN K (g 0 (T + 1))) (anti K (fun j k => cN K (g (j + 1) k)) T)
    rw [cN_add, cast_anti T]

theorem anti_smul (c : R) : ∀ T (f : Nat → Nat → R), K.mul c (anti K f T) = anti K (fun j k => K.mul c (f j k)) T
  | 0, f => rfl
  | T + 1, f => by
    show K.mul c (K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T)) = K.add (K.mul c (f 0 (T + 1))) (anti K (fun j k => K.mul c (f (j + 1) k)) T)
    rw [show anti K (fun j k => K.mul c (f (j + 1) k)) T = K.mul c (anti K (fun j k => f (j + 1) k) T) from
      (anti_smul c T (fun j k => f (j + 1) k)).symm]; lib_ring

/-- anti-diagonal sums only see the diagonal -/
theorem anti_diag : ∀ T (f g : Nat → Nat → R), (∀ j k, j + k = T → f j k = g j k) → anti K f T = anti K g T
  | 0, f, g, h => h 0 0 rfl
  | T + 1, f, g, h => by
    show K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T) = K.add (g 0 (T + 1)) (anti K (fun j k => g (j + 1) k) T)
    rw [h 0 (T + 1) (by lib_nat), anti_diag T _ _ (fun j k hjk => h (j + 1) k (by rw [← hjk]; lib_nat))]

theorem anti_zero_diag : ∀ T (f : Nat → Nat → R), (∀ j k, j + k = T → f j k = K.zero) → anti K f T = K.zero := by
  intro T f h
  rw [anti_diag K T f (fun _ _ => K.zero) h]
  exact anti_zero K _ (fun _ _ => rfl) T

/-- a list whose coefficients vanish from N on evaluates as Σ_{T<N} co T · y^T -/
theorem ev_co (y : R) : ∀ (l : List R) (N : Nat), (∀ T, N ≤ T → co K l T = K.zero) →
    ev K l y = sumN K (fun T => K.mul (co K l T) (pwR K y T)) N
  | [], N, _ => by
    show K.zero = _
    induction N with
    | zero => rfl
    | succ N ih =>
      show K.zero = K.add (sumN K (fun T => K.mul (co K [] T) (pwR K y T)) N) (K.mul K.zero (pwR K y N))
      rw [← ih (fun _ _ => rfl)]; lib_ring
  | c :: p, 0, h => by
    have hc : c = K.zero := h 0 (Nat.le_refl 0)
    have hp := ev_co y p 0 (fun T _ => h (T + 1) (Nat.zero_le _))
    show K.add c (K.mul y (ev K p y)) = K.zero
    rw [hc, hp]; show K.add K.zero (K.mul y K.zero) = K.zero; lib_ring
  | c :: p, N + 1, h => by
    have hp := ev_co y p N (fun T hT => h (T + 1) (Nat.succ_le_succ hT))
    show K.add c (K.mul y (ev K p y)) = _
    rw [sumN_shift, hp, ← sumN_mul]
    show K.add c _ = K.add (K.mul c K.one) _
    rw [show K.mul c K.one = c by lib_ring]
    congr 1
    exact sumN_ext K _ _ (fun T => by show K.mul y (K.mul (co K p T) (pwR K y T)) = K.mul (co K p T) (K.mul (pwR K y T) y); lib_ring) N

variable (O : ORing K) (F : OField.OF K O)

/-- α(m,k) = 1/(k!(m+k+1)!) -/
def α (m k : Nat) : R := F.inv (cN K (fact k * fact (m + k + 1)))

def pL (m Kk : Nat) : List R := ListRow.listF (α K O F m) 0 Kk

theorem co_pL_in (m Kk j : Nat) (hj : j < Kk) : co K (pL K O F m Kk) j = α K O F m j := by
  unfold pL; rw [ListRow.co_listF K _ Kk 0 j hj, Nat.zero_add]

theorem co_pL_out (m Kk j : Nat) (hj : Kk ≤ j) : co K (pL K O F m Kk) j = K.zero :=
  HeatLR.co_out K _ j (by unfold pL; rw [OneStep.len_listF]; exact hj)

theorem fpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : Nat) :
    O.le K.zero (cN K (fact a * fact b)) ∧ cN K (fact a * fact b) ≠ K.zero :=
  pos_of_ge_one K O h1 h10 _ (Nat.mul_le_mul (fact_pos a) (fact_pos b))

/-- the coefficient identity: X·Y·A·B = T!·N! with A, B the two denominators, cast and divided -/
theorem coef (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Y a1 a2 b1 b2 P : Nat)
    (h : P = (X * Y) * ((fact a1 * fact a2) * (fact b1 * fact b2))) :
    K.mul (cN K P) (K.mul (F.inv (cN K (fact a1 * fact a2))) (F.inv (cN K (fact b1 * fact b2)))) = cN K (X * Y) := by
  have hA := fpos K O h1 h10 a1 a2
  have hB := fpos K O h1 h10 b1 b2
  rw [h, cN_mul K (X * Y), cN_mul K (fact a1 * fact a2), show K.mul (K.mul (cN K (X * Y)) (K.mul (cN K (fact a1 * fact a2)) (cN K (fact b1 * fact b2))))
      (K.mul (F.inv (cN K (fact a1 * fact a2))) (F.inv (cN K (fact b1 * fact b2))))
      = K.mul (cN K (X * Y)) (K.mul (K.mul (cN K (fact a1 * fact a2)) (F.inv (cN K (fact a1 * fact a2))))
          (K.mul (cN K (fact b1 * fact b2)) (F.inv (cN K (fact b1 * fact b2))))) by lib_ring,
    F.mul_inv _ hA.2, F.mul_inv _ hB.2]
  lib_ring

/-- Nat: T!·N! = C(T,j)·C(N,ν+j)·(j!(ν+j)!)·(k!(ν+k+2)!) with T = j+k, N = T+2ν+2 (G kernel, ν = n+1) -/
theorem natG (n j k : Nat) :
    fact (j + k) * fact (j + k + 2 * (n + 1) + 2)
      = (LibBinom.C (j + k) j * LibBinom.C (j + k + 2 * (n + 1) + 2) (n + 1 + j))
        * ((fact j * fact (n + j + 1)) * (fact k * fact (n + 2 + k + 1))) := by
  have e1 := ch_fact (k + j) k j rfl
  have e2 := ch_fact ((n + 2 + k + 1) + (n + 1 + j)) (n + 2 + k + 1) (n + 1 + j) rfl
  rw [ch_C] at e1 e2
  rw [show j + k = k + j by lib_nat, show k + j + 2 * (n + 1) + 2 = (n + 2 + k + 1) + (n + 1 + j) by lib_nat,
    ← e1, ← e2, show n + j + 1 = n + 1 + j by lib_nat]
  lib_nat

/-- Nat, F kernel: T!·N! = C(T,j)·C(N,ν+1+j)·(j!(ν+1+j)!)·(k!(ν+1+k)!) -/
theorem natF (n j k : Nat) :
    fact (j + k) * fact (j + k + 2 * (n + 1) + 2)
      = (LibBinom.C (j + k) j * LibBinom.C (j + k + 2 * (n + 1) + 2) (n + 1 + 1 + j))
        * ((fact j * fact (n + 1 + j + 1)) * (fact k * fact (n + 1 + k + 1))) := by
  have e1 := ch_fact (k + j) k j rfl
  have e2 := ch_fact ((n + 1 + k + 1) + (n + 1 + 1 + j)) (n + 1 + k + 1) (n + 1 + 1 + j) rfl
  rw [ch_C] at e1 e2
  rw [show j + k = k + j by lib_nat, show k + j + 2 * (n + 1) + 2 = (n + 1 + k + 1) + (n + 1 + 1 + j) by lib_nat,
    ← e1, ← e2, show n + 1 + j + 1 = n + 1 + 1 + j by lib_nat]
  lib_nat

/-- the Cauchy-product coefficient of A_n·A_{n+2}, times T!N!, is the truncated G kernel sum -/
theorem coG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n Kk T : Nat) :
    K.mul (cN K (fact T * fact (T + 2 * (n + 1) + 2))) (co K (mulL K (pL K O F n Kk) (pL K O F (n + 2) Kk)) T)
      = cN K (WilsonTuran.antiN (WilsonTuran.gG Kk (n + 1)) T) := by
  rw [co_mulL, anti_smul, cast_anti]
  apply anti_diag; intro j k hjk
  cases Nat.lt_or_ge j Kk with
  | inr hj => rw [co_pL_out K O F n Kk j hj, WilsonTuran.gG_out1 Kk (n + 1) j k hj]; show _ = K.zero; lib_ring
  | inl hj =>
    cases Nat.lt_or_ge k Kk with
    | inr hk => rw [co_pL_out K O F (n + 2) Kk k hk, WilsonTuran.gG_out2 Kk (n + 1) j k hk]; show _ = K.zero; lib_ring
    | inl hk =>
      rw [co_pL_in K O F n Kk j hj, co_pL_in K O F (n + 2) Kk k hk, WilsonTuran.gG_in Kk (n + 1) j k hj hk, ← hjk]
      exact coef K O F h1 h10 _ _ j (n + j + 1) k (n + 2 + k + 1) _ (natG n j k)

theorem coF (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n Kk T : Nat) :
    K.mul (cN K (fact T * fact (T + 2 * (n + 1) + 2))) (co K (mulL K (pL K O F (n + 1) Kk) (pL K O F (n + 1) Kk)) T)
      = cN K (WilsonTuran.antiN (WilsonTuran.gF Kk (n + 1)) T) := by
  rw [co_mulL, anti_smul, cast_anti]
  apply anti_diag; intro j k hjk
  cases Nat.lt_or_ge j Kk with
  | inr hj => rw [co_pL_out K O F (n + 1) Kk j hj, WilsonTuran.gF_out1 Kk (n + 1) j k hj]; show _ = K.zero; lib_ring
  | inl hj =>
    cases Nat.lt_or_ge k Kk with
    | inr hk => rw [co_pL_out K O F (n + 1) Kk k hk, WilsonTuran.gF_out2 Kk (n + 1) j k hk]; show _ = K.zero; lib_ring
    | inl hk =>
      rw [co_pL_in K O F (n + 1) Kk j hj, co_pL_in K O F (n + 1) Kk k hk, WilsonTuran.gF_in Kk (n + 1) j k hj hk, ← hjk]
      exact coef K O F h1 h10 _ _ j (n + 1 + j + 1) k (n + 1 + k + 1) _ (natF n j k)

/-- **coefficientwise Turán for the truncated Wilson series** -/
theorem co_cmp (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n Kk T : Nat) :
    O.le (co K (mulL K (pL K O F n Kk) (pL K O F (n + 2) Kk)) T) (co K (mulL K (pL K O F (n + 1) Kk) (pL K O F (n + 1) Kk)) T) := by
  have hc := fpos K O h1 h10 T (T + 2 * (n + 1) + 2)
  have le := cN_mono K O h1 _ _ (WilsonTuran.anti_turan Kk (n + 1) T)
  rw [← coG K O F h1 h10 n Kk T, ← coF K O F h1 h10 n Kk T] at le
  exact GridQ.cancel K O F _ _ _ hc.1 hc.2 le

/-- the product coefficients vanish from 2Kk on -/
theorem co_hi (m1 m2 Kk : Nat) : ∀ T, 2 * Kk ≤ T → co K (mulL K (pL K O F m1 Kk) (pL K O F m2 Kk)) T = K.zero := by
  intro T hT
  rw [co_mulL]
  apply anti_zero_diag; intro j k hjk
  cases Nat.lt_or_ge j Kk with
  | inr hj => rw [co_pL_out K O F m1 Kk j hj]; lib_ring
  | inl hj =>
    cases Nat.lt_or_ge k Kk with
    | inr hk => rw [co_pL_out K O F m2 Kk k hk]; lib_ring
    | inl hk =>
      have a1 : j + 1 + (k + 1) ≤ Kk + Kk := TuranWin.add_le_add' hj hk
      have a2 : j + k + 1 + 1 ≤ j + k := by
        rw [show j + 1 + (k + 1) = j + k + 1 + 1 by lib_nat, show Kk + Kk = 2 * Kk by lib_nat] at a1
        exact Nat.le_trans a1 (by rw [hjk]; exact hT)
      exact absurd (Nat.le_trans (Nat.le_succ _) a2) (Nat.not_succ_le_self _)

/-- for y ≥ 0: (Σ α(n,·) y^·)(Σ α(n+2,·) y^·) ≤ (Σ α(n+1,·) y^·)² -/
theorem ev_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n Kk : Nat) (y : R) (hy : O.le K.zero y) :
    O.le (K.mul (ev K (pL K O F n Kk) y) (ev K (pL K O F (n + 2) Kk) y))
      (K.mul (ev K (pL K O F (n + 1) Kk) y) (ev K (pL K O F (n + 1) Kk) y)) := by
  rw [← SU2Wilson2D.ev_mulL, ← SU2Wilson2D.ev_mulL,
    ev_co K y _ (2 * Kk) (co_hi K O F n (n + 2) Kk), ev_co K y _ (2 * Kk) (co_hi K O F (n + 1) (n + 1) Kk)]
  apply Lagrange.sum_le_lt K O
  intro T _
  exact O.mul_le_mul_right _ _ _ (co_cmp K O F h1 h10 n Kk T) (AreaLower.pw_nn K O y hy h1 T)

/-- A_m = t^m Σ_k α(m,k) (t²)^k -/
def A (t : R) (m Kk : Nat) : R := K.mul (pwR K t m) (ev K (pL K O F m Kk) (K.mul t t))

theorem A_turan (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n Kk : Nat) :
    O.le (K.mul (A K O F t n Kk) (A K O F t (n + 2) Kk)) (K.mul (A K O F t (n + 1) Kk) (A K O F t (n + 1) Kk)) := by
  have hp : K.mul (pwR K t n) (pwR K t (n + 2)) = K.mul (pwR K t (n + 1)) (pwR K t (n + 1)) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add, show n + (n + 2) = n + 1 + (n + 1) by lib_nat]
  have le := ev_le K O F h1 h10 n Kk (K.mul t t) (O.mul_nonneg _ _ ht ht)
  have pp := O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht h1 n) (AreaLower.pw_nn K O t ht h1 (n + 2))
  have m := O.mul_le_mul_right _ _ _ le pp
  unfold A
  rw [show K.mul (K.mul (pwR K t n) (ev K (pL K O F n Kk) (K.mul t t))) (K.mul (pwR K t (n + 2)) (ev K (pL K O F (n + 2) Kk) (K.mul t t)))
      = K.mul (K.mul (ev K (pL K O F n Kk) (K.mul t t)) (ev K (pL K O F (n + 2) Kk) (K.mul t t))) (K.mul (pwR K t n) (pwR K t (n + 2))) by lib_ring,
    show K.mul (K.mul (pwR K t (n + 1)) (ev K (pL K O F (n + 1) Kk) (K.mul t t))) (K.mul (pwR K t (n + 1)) (ev K (pL K O F (n + 1) Kk) (K.mul t t)))
      = K.mul (K.mul (ev K (pL K O F (n + 1) Kk) (K.mul t t)) (ev K (pL K O F (n + 1) Kk) (K.mul t t))) (K.mul (pwR K t n) (pwR K t (n + 2))) by rw [hp]; lib_ring]
  exact m

/-- the k-th Wilson term is (m+1)·t^m·α(m,k)·(t²)^k (ballot) -/
theorem term_eq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (m k : Nat) :
    term K O F t m k = K.mul (cN K (m + 1)) (K.mul (pwR K t m) (K.mul (α K O F m k) (pwR K (K.mul t t) k))) := by
  have hb := WilsonBallot.ballot m k
  have hA := fpos K O h1 h10 k (m + k + 1)
  have hF := pos_of_ge_one K O h1 h10 _ (fact_pos (m + 2 * k))
  have e1 : K.mul (cN K (SU2Haar.P (m + 2 * k) 0 m)) (cN K (fact k * fact (m + k + 1)))
      = K.mul (cN K (m + 1)) (cN K (fact (m + 2 * k))) := by
    rw [← cN_mul, ← cN_mul, hb]
  have eP : cN K (SU2Haar.P (m + 2 * k) 0 m) = K.mul (K.mul (cN K (m + 1)) (cN K (fact (m + 2 * k)))) (α K O F m k) := by
    unfold α
    rw [← e1, show K.mul (K.mul (cN K (SU2Haar.P (m + 2 * k) 0 m)) (cN K (fact k * fact (m + k + 1)))) (F.inv (cN K (fact k * fact (m + k + 1))))
        = K.mul (cN K (SU2Haar.P (m + 2 * k) 0 m)) (K.mul (cN K (fact k * fact (m + k + 1))) (F.inv (cN K (fact k * fact (m + k + 1))))) by lib_ring,
      F.mul_inv _ hA.2]
    lib_ring
  have hpw : pwR K t (m + 2 * k) = K.mul (pwR K t m) (pwR K (K.mul t t) k) := by
    rw [GKS.pwR_add, GKS2.pwR_mul, show 2 * k = k + k by lib_nat, GKS.pwR_add]
  show K.mul (K.mul (pwR K t (m + 2 * k)) (F.inv (cN K (fact (m + 2 * k))))) (cN K (SU2Haar.P (m + 2 * k) 0 m)) = _
  rw [eP, hpw, show K.mul (K.mul (K.mul (pwR K t m) (pwR K (K.mul t t) k)) (F.inv (cN K (fact (m + 2 * k)))))
      (K.mul (K.mul (cN K (m + 1)) (cN K (fact (m + 2 * k)))) (α K O F m k))
      = K.mul (K.mul (cN K (fact (m + 2 * k))) (F.inv (cN K (fact (m + 2 * k)))))
          (K.mul (cN K (m + 1)) (K.mul (pwR K t m) (K.mul (α K O F m k) (pwR K (K.mul t t) k)))) by lib_ring,
    F.mul_inv _ hF.2]
  lib_ring

theorem cS_sum (t : R) (m : Nat) : ∀ Kk, cS K O F t m Kk = sumN K (fun k => term K O F t m k) Kk
  | 0 => rfl
  | Kk + 1 => by
    show K.add (cS K O F t m Kk) (term K O F t m Kk) = K.add (sumN K (fun k => term K O F t m k) Kk) (term K O F t m Kk)
    rw [cS_sum t m Kk]

theorem ev_pL (m Kk : Nat) (y : R) : ev K (pL K O F m Kk) y = sumN K (fun k => K.mul (α K O F m k) (pwR K y k)) Kk := by
  rw [ev_co K y _ Kk (fun T hT => co_pL_out K O F m Kk T hT)]
  exact SecondRing.sumN_ext_lt K _ _ Kk (fun k hk => by rw [co_pL_in K O F m Kk k hk])

/-- c_m = (m+1)·A_m -/
theorem cS_eq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (m Kk : Nat) :
    cS K O F t m Kk = K.mul (cN K (m + 1)) (A K O F t m Kk) := by
  unfold A
  rw [cS_sum, ev_pL, ← sumN_mul, ← sumN_mul]
  exact sumN_ext K _ _ (fun k => term_eq K O F h1 h10 t m k) Kk

/-- **The truncated Wilson weight has log-concave a_n = c_n/(n+1)**: for t ≥ 0, every n and every truncation Kk,
    (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}²,  c_m = SU2CharExp.cS t m Kk. -/
theorem wilson_lc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n Kk : Nat) :
    O.le (K.mul (cN K ((n + 2) * (n + 2))) (K.mul (cS K O F t n Kk) (cS K O F t (n + 2) Kk)))
      (K.mul (cN K ((n + 1) * (n + 3))) (K.mul (cS K O F t (n + 1) Kk) (cS K O F t (n + 1) Kk))) := by
  rw [cS_eq K O F h1 h10 t n Kk, cS_eq K O F h1 h10 t (n + 2) Kk, cS_eq K O F h1 h10 t (n + 1) Kk,
    show n + 2 + 1 = n + 3 by lib_nat, show n + 1 + 1 = n + 2 by lib_nat, cN_mul, cN_mul]
  have le := A_turan K O F h1 h10 t ht n Kk
  have M0 : O.le K.zero (K.mul (K.mul (cN K (n + 1)) (cN K (n + 3))) (K.mul (cN K (n + 2)) (cN K (n + 2)))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (cN_nn K O h1 _) (cN_nn K O h1 _)) (O.mul_nonneg _ _ (cN_nn K O h1 _) (cN_nn K O h1 _))
  have m := O.mul_le_mul_right _ _ _ le M0
  rw [show K.mul (K.mul (cN K (n + 2)) (cN K (n + 2))) (K.mul (K.mul (cN K (n + 1)) (A K O F t n Kk)) (K.mul (cN K (n + 3)) (A K O F t (n + 2) Kk)))
      = K.mul (K.mul (A K O F t n Kk) (A K O F t (n + 2) Kk)) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 3))) (K.mul (cN K (n + 2)) (cN K (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 1)) (cN K (n + 3))) (K.mul (K.mul (cN K (n + 2)) (A K O F t (n + 1) Kk)) (K.mul (cN K (n + 2)) (A K O F t (n + 1) Kk)))
      = K.mul (K.mul (A K O F t (n + 1) Kk) (A K O F t (n + 1) Kk)) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 3))) (K.mul (cN K (n + 2)) (cN K (n + 2)))) by lib_ring]
  exact m

end WilsonTuranF

#print axioms WilsonTuranF.ch_C
#print axioms WilsonTuranF.cast_anti
#print axioms WilsonTuranF.anti_smul
#print axioms WilsonTuranF.anti_diag
#print axioms WilsonTuranF.anti_zero_diag
#print axioms WilsonTuranF.ev_co
#print axioms WilsonTuranF.coef
#print axioms WilsonTuranF.natG
#print axioms WilsonTuranF.natF
#print axioms WilsonTuranF.coG
#print axioms WilsonTuranF.coF
#print axioms WilsonTuranF.co_cmp
#print axioms WilsonTuranF.co_hi
#print axioms WilsonTuranF.ev_le
#print axioms WilsonTuranF.A_turan
#print axioms WilsonTuranF.term_eq
#print axioms WilsonTuranF.cS_sum
#print axioms WilsonTuranF.ev_pL
#print axioms WilsonTuranF.cS_eq
#print axioms WilsonTuranF.wilson_lc
#print axioms WilsonTuranF.co_pL_in
#print axioms WilsonTuranF.co_pL_out
#print axioms WilsonTuranF.fpos
