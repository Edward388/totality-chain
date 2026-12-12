/-
  lang/TwistFrob — T49 (Kummer step): **monomials, powers of x and Frobenius in K[x]/(x^n − c)** (lang/TwistRing).
    gt_nsm, gt_sum, char_T    coefficients of k·u and of finite sums; q·1 = 0 in K ⇒ q·1 = 0 in K[x]/(x^n − c)
    frob_sum                  (Σ u_a)^p = Σ u_a^p when K has prime characteristic p
    mono_mul_t                (s x^a)(t x^b) = s t c^cr(a,b) x^(a+b)
    xT, x_pow, x_pow_top      x = 1·x^1; x^j = x^j (j < n), x^n = c
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistRing
import lang.GroupRingFrob

namespace TwistFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing

variable {R : Type} (K : CRing R) (m : Nat) (c : R)

theorem gt_nsm (x : V R (m + 1)) (d : Zp m) : ∀ k, gt K m (nsm (tring m K c) k x) d = nsm K k (gt K m x d)
  | 0 => gt_tb K m (fun _ => K.zero) d
  | k + 1 => by
    show gt K m (gadd K m (nsm (tring m K c) k x) x) d = K.add (nsm K k (gt K m x d)) (gt K m x d)
    unfold gadd; rw [gt_tb, gt_nsm x d k]

theorem gt_sum {A : Type} (h : A → V R (m + 1)) (d : Zp m) : ∀ l : List A,
    gt K m (sumK (tring m K c) h l) d = sumK K (fun a => gt K m (h a) d) l
  | [] => gt_tb K m (fun _ => K.zero) d
  | a :: l => by
    show gt K m (gadd K m (h a) (sumK (tring m K c) h l)) d = K.add (gt K m (h a) d) (sumK K (fun a => gt K m (h a) d) l)
    unfold gadd; rw [gt_tb, gt_sum h d l]

theorem char_T (q : Nat) (hq : nsm K q K.one = K.zero) : nsm (tring m K c) q (tring m K c).one = (tring m K c).zero :=
  GroupRing.ext K m _ _ (fun d => by
    rw [gt_nsm, nsm_eq_mul, hq, zero_mul']
    exact (gt_tb K m (fun _ => K.zero) d).symm)

theorem frob_sum (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) {A : Type} (f : A → V R (m + 1)) : ∀ l : List A,
    pw (tring m K c) (sumK (tring m K c) f l) (j + 1 + 1) = sumK (tring m K c) (fun a => pw (tring m K c) (f a) (j + 1 + 1)) l
  | [] => GroupRingFrob.pw_zero_succ' (tring m K c) (j + 1)
  | a :: l => by
    show pw (tring m K c) ((tring m K c).add (f a) (sumK (tring m K c) f l)) (j + 1 + 1) = (tring m K c).add _ _
    rw [frob_add (tring m K c) j hpr (char_T K m c _ hp), frob_sum j hpr hp f l]

/-- **(s x^a)(t x^b) = s t c^cr(a,b) x^(a+b).** -/
theorem mono_mul_t (a b : Zp m) (s t : R) :
    tmul m K c (GroupRingFrob.mono K m a s) (GroupRingFrob.mono K m b t) = GroupRingFrob.mono K m ((ring m).add a b) (K.mul (K.mul s t) (W m K c a b)) :=
  GroupRing.ext K m _ _ (fun d => by
    rw [gt_tmul, GroupRingFrob.gt_mono]
    have e : sumK K (fun x => K.mul (K.mul (gt K m (GroupRingFrob.mono K m a s) x) (gt K m (GroupRingFrob.mono K m b t) (tsb m d x))) (W m K c x (tsb m d x))) (GroupRing.L m)
        = sumK K (fun x => K.mul (delta K x a) ((fun y => K.mul (K.mul (K.mul s t) (W m K c y (tsb m d y))) (delta K (tsb m d y) b)) x)) (GroupRing.L m) :=
      sumK_ext K _ _ (fun x => by
        rw [GroupRingFrob.gt_mono, GroupRingFrob.gt_mono]
        show K.mul (K.mul (K.mul s (delta K x a)) (K.mul t (delta K (tsb m d x) b))) (W m K c x (tsb m d x))
          = K.mul (delta K x a) (K.mul (K.mul (K.mul s t) (W m K c x (tsb m d x))) (delta K (tsb m d x) b))
        lib_ring) _
    rw [e]
    refine (pick K _ (CMInert.complete_allZ m K) _ a).trans ?_
    show K.mul (K.mul (K.mul s t) (W m K c a (tsb m d a))) (delta K (tsb m d a) b)
      = K.mul (K.mul (K.mul s t) (W m K c a b)) (delta K d ((ring m).add a b))
    have h1 : K.mul (delta K (tsb m d a) b) (W m K c a (tsb m d a)) = K.mul (delta K (tsb m d a) b) (W m K c a b) :=
      delta_mul K (fun y => W m K c a y) (tsb m d a) b
    have h2 : delta K (tsb m d a) b = delta K d ((ring m).add a b) := GroupRingFrob.delta_shift K m a b d
    calc K.mul (K.mul (K.mul s t) (W m K c a (tsb m d a))) (delta K (tsb m d a) b)
        = K.mul (K.mul s t) (K.mul (delta K (tsb m d a) b) (W m K c a (tsb m d a))) := by lib_ring
      _ = K.mul (K.mul s t) (K.mul (delta K (tsb m d a) b) (W m K c a b)) := by rw [h1]
      _ = K.mul (K.mul (K.mul s t) (W m K c a b)) (delta K d ((ring m).add a b)) := by rw [h2]; lib_ring)

/-- x = 1·x^1. -/
def xT : V R (m + 1) := GroupRingFrob.mono K m (ring m).one K.one

theorem mk_val' (j : Nat) (h : j < m + 1) : (mk m j).val = j := md_small m j h

theorem one_val (h : 1 < m + 1) : ((ring m).one).val = 1 := md_small m 1 h

theorem add_one_mk (j : Nat) (h : j + 1 < m + 1) : (ring m).add (mk m j) (ring m).one = mk m (j + 1) :=
  Subtype.ext (by
    show md m ((mk m j).val + ((ring m).one).val) = md m (j + 1)
    rw [mk_val' m j (Nat.lt_of_succ_lt h), one_val m (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le j)) h)])

theorem top_add (hm : 1 < m + 1) : (ring m).add (mk m m) (ring m).one = (ring m).zero :=
  Subtype.ext (by
    show md m ((mk m m).val + ((ring m).one).val) = md m 0
    rw [mk_val' m m (Nat.lt_succ_self m), one_val m hm, md_self]
    rfl)

theorem w_small (j : Nat) (h : j + 1 < m + 1) : W m K c (mk m j) (ring m).one = K.one := by
  unfold W cr
  rw [mk_val' m j (Nat.lt_of_succ_lt h), one_val m (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le j)) h)]
  rw [cge_zero_of_lt (m + 1) (j + 1) h]
  rfl

theorem w_top (hm : 1 < m + 1) : W m K c (mk m m) (ring m).one = c := by
  unfold W cr
  rw [mk_val' m m (Nat.lt_succ_self m), one_val m hm]
  have e : cge (m + 1) (m + 1) = 1 := cge_le (m + 1) 0
  rw [e]
  exact K.one_mul c

theorem x_pow : ∀ j, j < m + 1 → pw (tring m K c) (xT K m) j = GroupRingFrob.mono K m (mk m j) K.one
  | 0, _ => GroupRing.ext K m _ _ (fun d => by
      show gt K m (gone K m) d = gt K m (GroupRingFrob.mono K m (ring m).zero K.one) d
      unfold gone
      rw [gt_tb, GroupRingFrob.gt_mono, K.one_mul])
  | j + 1, h => by
    show tmul m K c (pw (tring m K c) (xT K m) j) (xT K m) = _
    rw [x_pow j (Nat.lt_of_succ_lt h)]
    unfold xT
    rw [mono_mul_t, add_one_mk m j h, w_small K m c j h, K.one_mul, K.one_mul]

/-- **x^n = c.** -/
theorem x_pow_top (hm : 1 < m + 1) : pw (tring m K c) (xT K m) (m + 1) = GroupRingFrob.mono K m (ring m).zero c := by
  show tmul m K c (pw (tring m K c) (xT K m) m) (xT K m) = _
  rw [x_pow K m c m (Nat.lt_succ_self m)]
  unfold xT
  rw [mono_mul_t, top_add m hm, w_top K m c hm, K.one_mul, K.one_mul]

end TwistFrob

#print axioms TwistFrob.gt_nsm
#print axioms TwistFrob.gt_sum
#print axioms TwistFrob.char_T
#print axioms TwistFrob.frob_sum
#print axioms TwistFrob.mono_mul_t
#print axioms TwistFrob.xT
#print axioms TwistFrob.mk_val'
#print axioms TwistFrob.one_val
#print axioms TwistFrob.add_one_mk
#print axioms TwistFrob.top_add
#print axioms TwistFrob.w_small
#print axioms TwistFrob.w_top
#print axioms TwistFrob.x_pow
#print axioms TwistFrob.x_pow_top
