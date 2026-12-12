/-
  lang/CycUnit — T49 (general prime ℓ = m + 1): **the ℓ-th root of unity u = [σ] in R[C_ℓ]/(N)**.
    qmap_pw      the quotient map commutes with powers
    u_pow        u^k = [σ^k]
    u_ell        u^ℓ = 1
    sum_allZ     Σ_(x ∈ {0..n−1}) F(x) = Σ_(i<n) F(i)  (the list allZ)
    sum_scaled   Σ_x δ(b, x·c) = 1 for c ≠ 0 in 𝔽_ℓ (x ↦ xc is a permutation)
    gs_u         Σ_(i<ℓ) (u^c)^i = 0 for ℓ ∤ c (the geometric sum is the class of N)
    cyc_char     nsm q 1 = 0 in R ⇒ nsm q 1 = 0 in R[C_ℓ]/(N)
    iota, iota_add, iota_mul, iota_one, iota_zero      R → R[C_ℓ]/(N), a ↦ [a·σ⁰] is a ring map
  No field extension is used: R[C_ℓ]/(N) = R[x]/(Φ_ℓ) always contains a root u of Φ_ℓ.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycRing
import lang.CycChar
import lang.GroupRingFrob
import lang.Teich
import lang.TwoPower
import lang.NthEis
import lib.RingTac

namespace CycUnit

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CycRing

variable {R : Type} (K : CRing R) (m : Nat)

theorem qmap_pw (x : V R (m + 1)) : ∀ k, pw (cyc K m) (qmap K m x) k = qmap K m (pw (gring K m) x k)
  | 0 => (qmap_one K m).symm
  | k + 1 => by
    show (cyc K m).mul (pw (cyc K m) (qmap K m x) k) (qmap K m x) = qmap K m (gmul K m (pw (gring K m) x k) x)
    rw [qmap_pw x k, qmap_mul]

/-- σ = the generator of C_ℓ. -/
def sig : V R (m + 1) := mono K m (ring m).one K.one
/-- u = [σ]. -/
def u : C K m := qmap K m (sig K m)

theorem u_pow (k : Nat) : pw (cyc K m) (u K m) k = qmap K m (mono K m (nsm (ring m) k (ring m).one) K.one) := by
  unfold u sig
  rw [qmap_pw, mono_pow, NthEis.pw_one K k]

theorem gone_mono : gone K m = mono K m (ring m).zero K.one :=
  (mono_pow K m (ring m).one K.one 0)

/-- **u^ℓ = 1**. -/
theorem u_ell : pw (cyc K m) (u K m) (m + 1) = (cyc K m).one := by
  rw [u_pow, ZMod.char_p m, ← gone_mono]
  rfl

/-- 0, 1, …, n − 1. -/
def rng : Nat → List Nat
  | 0 => []
  | n + 1 => rng n ++ [n]

/-- the list allZ enumerates 0, …, n − 1. -/
theorem sum_allZ {S : Type} (E : CRing S) (F : Zp m → S) : ∀ n,
    sumK E F (CMInert.allZ m n) = sumK E (fun i => F (mk m i)) (rng n)
  | 0 => rfl
  | n + 1 => by
    show sumK E F (CMInert.allZ m n ++ [mk m n]) = sumK E (fun i => F (mk m i)) (rng n ++ [n])
    rw [sumK_append, sumK_append, sum_allZ E F n]
    rfl

/-- **x ↦ x·c permutes 𝔽_ℓ**: Σ_x δ(b, x·c) = 1 for c ≠ 0. -/
theorem sum_scaled (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (c : Zp (n + 1))
    (hc : c ≠ (ring (n + 1)).zero) (b : Zp (n + 1)) :
    sumK K (fun x => delta K b ((ring (n + 1)).mul x c)) (L (n + 1)) = K.one := by
  have hi := ZMod.inv_exists n hpr c hc
  have e := reindex K (L (n + 1)) (CMInert.complete_allZ (n + 1) K)
    (fun x => (ring (n + 1)).mul x c) (fun y => (ring (n + 1)).mul y (pw (ring (n + 1)) c n))
    (fun x => by
      show (ring (n + 1)).mul ((ring (n + 1)).mul x c) (pw (ring (n + 1)) c n) = x
      calc (ring (n + 1)).mul ((ring (n + 1)).mul x c) (pw (ring (n + 1)) c n)
          = (ring (n + 1)).mul x ((ring (n + 1)).mul (pw (ring (n + 1)) c n) c) := by lib_ring
        _ = (ring (n + 1)).mul x (ring (n + 1)).one := by rw [hi]
        _ = x := by lib_ring)
    (fun y => by
      show (ring (n + 1)).mul ((ring (n + 1)).mul y (pw (ring (n + 1)) c n)) c = y
      calc (ring (n + 1)).mul ((ring (n + 1)).mul y (pw (ring (n + 1)) c n)) c
          = (ring (n + 1)).mul y ((ring (n + 1)).mul (pw (ring (n + 1)) c n) c) := by lib_ring
        _ = (ring (n + 1)).mul y (ring (n + 1)).one := by rw [hi]
        _ = y := by lib_ring)
    (fun y => delta K b y)
  exact e.trans ((sumK_ext K _ _ (fun y => delta_symm K b y) (L (n + 1))).trans (CMInert.complete_allZ (n + 1) K b))

theorem nsm_mk (k : Nat) : nsm (ring m) k (ring m).one = mk m k := Subtype.ext (nsm_one_val m k)

/-- the geometric sum in the group ring: Σ_(i<n) σ^(ci). -/
def gG (c : Nat) : Nat → V R (m + 1)
  | 0 => gzero K m
  | n + 1 => gadd K m (mono K m (nsm (ring m) (c * n) (ring m).one) K.one) (gG c n)

theorem gs_qmap (c : Nat) : ∀ n, CycChar.gs (cyc K m) (pw (cyc K m) (u K m) c) n = qmap K m (gG K m c n)
  | 0 => (qmap_zero K m).symm
  | n + 1 => by
    show (cyc K m).add (pw (cyc K m) (pw (cyc K m) (u K m) c) n) (CycChar.gs (cyc K m) (pw (cyc K m) (u K m) c) n) =
      qmap K m (gadd K m (mono K m (nsm (ring m) (c * n) (ring m).one) K.one) (gG K m c n))
    rw [gs_qmap c n, qmap_add, TwoPower.pwpow, u_pow]

theorem gt_gG (c : Nat) (b : Zp m) : ∀ n, gt K m (gG K m c n) b =
    sumK K (fun i => delta K b ((ring m).mul (mk m i) (nsm (ring m) c (ring m).one))) (rng n)
  | 0 => by
    show gt K m (gzero K m) b = K.zero
    unfold gzero; rw [gt_tb]
  | n + 1 => by
    show gt K m (gadd K m (mono K m (nsm (ring m) (c * n) (ring m).one) K.one) (gG K m c n)) b =
      sumK K (fun i => delta K b ((ring m).mul (mk m i) (nsm (ring m) c (ring m).one))) (rng n ++ [n])
    unfold gadd
    rw [gt_tb, gt_mono, gt_gG c b n, sumK_append]
    have e : nsm (ring m) (c * n) (ring m).one = (ring m).mul (mk m n) (nsm (ring m) c (ring m).one) := by
      rw [nsm_mul_nat, Teich.nsm_one_mul (ring m) n (nsm (ring m) c (ring m).one), nsm_mk m n]
    rw [e]
    show K.add (K.mul K.one (delta K b ((ring m).mul (mk m n) (nsm (ring m) c (ring m).one))))
        (sumK K (fun i => delta K b ((ring m).mul (mk m i) (nsm (ring m) c (ring m).one))) (rng n)) =
      K.add (sumK K (fun i => delta K b ((ring m).mul (mk m i) (nsm (ring m) c (ring m).one))) (rng n))
        (K.add (delta K b ((ring m).mul (mk m n) (nsm (ring m) c (ring m).one))) K.zero)
    lib_ring

/-- **Σ_(i<ℓ) (u^c)^i = 0** for ℓ ∤ c, ℓ = n + 2 prime. -/
theorem gs_u (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (c : Nat)
    (hc : nsm (ring (n + 1)) c (ring (n + 1)).one ≠ (ring (n + 1)).zero) :
    CycChar.gs (cyc K (n + 1)) (pw (cyc K (n + 1)) (u K (n + 1)) c) (n + 1 + 1) = (cyc K (n + 1)).zero := by
  rw [gs_qmap]
  have hN : gG K (n + 1) c (n + 1 + 1) = NN K (n + 1) := ext K (n + 1) _ _ (fun b => by
    rw [gt_gG]
    unfold NN
    rw [gt_tb]
    exact (sum_allZ (n + 1) K (fun x => delta K b ((ring (n + 1)).mul x (nsm (ring (n + 1)) c (ring (n + 1)).one))) (n + 1 + 1)).symm.trans
      (sum_scaled K n hpr _ hc b))
  rw [hN, qmap_NN]

/-- characteristic q passes to R[C_ℓ]/(N). -/
theorem cyc_char (q : Nat) (hq : nsm K q K.one = K.zero) : nsm (cyc K m) q (cyc K m).one = (cyc K m).zero := by
  have h : ∀ k, nsm (cyc K m) k (cyc K m).one = qmap K m (nsm (gring K m) k (gring K m).one) := fun k => by
    induction k with
    | zero => exact (qmap_zero K m).symm
    | succ k ih =>
      show (cyc K m).add (nsm (cyc K m) k (cyc K m).one) (cyc K m).one = qmap K m (gadd K m (nsm (gring K m) k (gring K m).one) (gone K m))
      rw [ih, qmap_add]
      rfl
  rw [h, char_G K m q hq]
  exact qmap_zero K m

/-- the scalars: a ↦ [a σ⁰]. -/
def iota (a : R) : C K m := qmap K m (mono K m (ring m).zero a)

theorem iota_add (a b : R) : iota K m (K.add a b) = (cyc K m).add (iota K m a) (iota K m b) := by
  unfold iota
  rw [← qmap_add]
  exact congrArg (qmap K m) (ext K m _ _ (fun c => by unfold gadd; rw [gt_tb, gt_mono, gt_mono, gt_mono]; lib_ring))

theorem iota_mul (a b : R) : iota K m (K.mul a b) = (cyc K m).mul (iota K m a) (iota K m b) := by
  unfold iota
  rw [← qmap_mul, mono_mul, show (ring m).add (ring m).zero (ring m).zero = (ring m).zero by lib_ring]

theorem iota_one : iota K m K.one = (cyc K m).one := by
  unfold iota
  rw [← gone_mono]
  rfl

theorem iota_zero : iota K m K.zero = (cyc K m).zero := by
  unfold iota
  rw [← qmap_zero K m]
  exact congrArg (qmap K m) (ext K m _ _ (fun c => by unfold gzero; rw [gt_tb, gt_mono]; lib_ring))

end CycUnit

#print axioms CycUnit.qmap_pw
#print axioms CycUnit.u_pow
#print axioms CycUnit.gone_mono
#print axioms CycUnit.u_ell
#print axioms CycUnit.sum_allZ
#print axioms CycUnit.sum_scaled
#print axioms CycUnit.nsm_mk
#print axioms CycUnit.gs_qmap
#print axioms CycUnit.gt_gG
#print axioms CycUnit.gs_u
#print axioms CycUnit.cyc_char
#print axioms CycUnit.iota_add
#print axioms CycUnit.iota_mul
#print axioms CycUnit.iota_one
#print axioms CycUnit.iota_zero
