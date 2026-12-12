/-
  lang/SimpCup1T — SC_MAP step S4b, piece (b2b-4): summing the piece identities of lang/SimpCup1P over i < p.
  The front faces telescope (s_i Fr(i+1) = (−1)^(q+1) s_(i+1) Fr(i+1), s_i = (−1)^(i(q+1))), the full face sums
  T(i) = δu(F_i) v(M_i) assemble to δu ∪₁ v, and what is left is the middle sum B (the δv part) and the end faces:
      δ(u ∪₁ v)(σ) + s_p (−1)^(q+1) Σ_(i<p) s_i (e0(i) + e1(i)) + (−1)^(q+1) (e0(p) + e1(p))
        = (δu ∪₁ v)(σ) + s_p Σ_(i<p) s_i B(i)          (|σ| = p + q + 1).
    s_succ, cob_mul, tt_p, tele_add, alg, pt, tele
  Lean 4 core plus lang/SimpCup1P and lang/SimpRevCob; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SimpCup1P
import lang.SimpRevCob

namespace SimpCup1T

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1S SimpCup1P

variable {R : Type} (K : CRing R)

/-- s_(i+1) = s_i (−1)^(q+1). -/
theorem s_succ (i q : Nat) : sg K ((i + 1) * (q + 1)) = K.mul (sg K (i * (q + 1))) (sg K (q + 1)) := by
  have e : (i + 1) * (q + 1) = i * (q + 1) + (q + 1) := by lib_nat
  rw [e, sg_add K (i * (q + 1)) (q + 1)]

/-- δu(F_i) v(M_i) = T(i). -/
theorem cob_mul (p q : Nat) (u v : List Nat → R) (σ : List Nat) (i : Nat) :
    K.mul (cob K (p + 1) u (front i q σ)) (v (mid i q σ)) = tt K p q u v σ i := by
  show K.mul (sum (toSemi K) (fun k => K.mul (sg K k) (u (del (front i q σ) k))) (rng (p + 1 + 1))) (v (mid i q σ))
    = sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (u (del (front i q σ) k)) (v (mid i q σ)))) (rng (p + 1 + 1))
  refine (LibSum.sum_mul (toSemi K) _ _ _).trans (LibSum.sum_ext (toSemi K) _ _ (fun k => ?_) _)
  show K.mul (K.mul (sg K k) (u (del (front i q σ) k))) (v (mid i q σ))
    = K.mul (sg K k) (K.mul (u (del (front i q σ) k)) (v (mid i q σ)))
  lib_ring

/-- T(p) has no back faces. -/
theorem tt_p (p q : Nat) (u v : List Nat → R) (σ : List Nat) :
    tt K p q u v σ p = K.add (K.add (fr K q u v σ p) (e0 K q u v σ p)) (e1 K q u v σ p) := by
  show sum (toSemi K) _ (rng (p + 1 + 1)) = _
  rw [sum_rng_succ (toSemi K) _ (p + 1), sum_rng_succ (toSemi K) _ p]
  rfl

/-- telescoping in additive form: Σ_(i<n) f(i+1) + f 0 = Σ_(i<n) f i + f n. -/
theorem tele_add (f : Nat → R) : ∀ n : Nat,
    K.add (sum (toSemi K) (fun i => f (i + 1)) (rng n)) (f 0) = K.add (sum (toSemi K) f (rng n)) (f n)
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ (toSemi K) (fun i => f (i + 1)) n, sum_rng_succ (toSemi K) f n]
    have ih := tele_add f n
    calc K.add (K.add (sum (toSemi K) (fun i => f (i + 1)) (rng n)) (f (n + 1))) (f 0)
        = K.add (K.add (sum (toSemi K) (fun i => f (i + 1)) (rng n)) (f 0)) (f (n + 1)) := by lib_ring
      _ = K.add (K.add (sum (toSemi K) f (rng n)) (f n)) (f (n + 1)) := by rw [ih]

/-- the ring bookkeeping of the assembly, with the sums as variables. -/
theorem alg (sp c XA XE XB XT XF XF1 F0 Fp E0 E1 : R) (hs : K.mul sp sp = K.one)
    (H : K.add XA (K.mul c (K.add XF XE)) = K.add (K.add (K.mul c XF1) XB) (K.mul c XT))
    (Tl : K.add XF1 F0 = K.add XF (K.mul sp Fp)) (h0 : F0 = K.zero) :
    K.add (K.add (K.mul sp XA) (K.mul sp (K.mul c XE))) (K.mul c (K.add E0 E1))
      = K.add (K.mul (K.mul sp c) (K.add XT (K.mul sp (K.add (K.add Fp E0) E1)))) (K.mul sp XB) := by
  have key : K.add (K.add (K.add (K.mul sp XA) (K.mul sp (K.mul c XE))) (K.mul c (K.add E0 E1)))
      (K.neg (K.add (K.mul (K.mul sp c) (K.add XT (K.mul sp (K.add (K.add Fp E0) E1)))) (K.mul sp XB)))
    = K.add (K.add (K.add
        (K.mul sp (K.add (K.add XA (K.mul c (K.add XF XE))) (K.neg (K.add (K.add (K.mul c XF1) XB) (K.mul c XT)))))
        (K.mul (K.mul sp c) (K.add (K.add XF1 F0) (K.neg (K.add XF (K.mul sp Fp))))))
        (K.mul (K.neg (K.mul sp c)) F0))
        (K.mul (K.neg (K.mul c (K.add E0 E1))) (K.add (K.mul sp sp) (K.neg K.one))) := by
    lib_ring
  have z : K.add (K.add (K.add
        (K.mul sp (K.add (K.add XA (K.mul c (K.add XF XE))) (K.neg (K.add (K.add (K.mul c XF1) XB) (K.mul c XT)))))
        (K.mul (K.mul sp c) (K.add (K.add XF1 F0) (K.neg (K.add XF (K.mul sp Fp))))))
        (K.mul (K.neg (K.mul sp c)) F0))
        (K.mul (K.neg (K.mul c (K.add E0 E1))) (K.add (K.mul sp sp) (K.neg K.one))) = K.zero := by
    rw [H, Tl, hs, h0]
    lib_ring
  have d := key.trans z
  calc _ = K.add (K.add (K.add (K.add (K.mul sp XA) (K.mul sp (K.mul c XE))) (K.mul c (K.add E0 E1)))
          (K.neg (K.add (K.mul (K.mul sp c) (K.add XT (K.mul sp (K.add (K.add Fp E0) E1)))) (K.mul sp XB))))
          (K.add (K.mul (K.mul sp c) (K.add XT (K.mul sp (K.add (K.add Fp E0) E1)))) (K.mul sp XB)) := by lib_ring
    _ = K.add K.zero (K.add (K.mul (K.mul sp c) (K.add XT (K.mul sp (K.add (K.add Fp E0) E1)))) (K.mul sp XB)) := by
          rw [d]
    _ = _ := by lib_ring

section
variable (p q : Nat) (u v : List Nat → R) (σ : List Nat)

/-- s_i Σ_k term_i(k). -/
def sA (i : Nat) : R := K.mul (sg K (i * (q + 1))) (sum (toSemi K) (term K i q u v σ) (rng (p + q + 1)))
/-- s_i Fr(i). -/
def sF (i : Nat) : R := K.mul (sg K (i * (q + 1))) (fr K q u v σ i)
/-- s_i (e0(i) + e1(i)). -/
def sE (i : Nat) : R := K.mul (sg K (i * (q + 1))) (K.add (e0 K q u v σ i) (e1 K q u v σ i))
/-- s_i B(i). -/
def sB (i : Nat) : R := K.mul (sg K (i * (q + 1))) (bb K q u v σ i)
/-- s_i T(i). -/
def sT (i : Nat) : R := K.mul (sg K (i * (q + 1))) (tt K p q u v σ i)
end

/-- the piece identity times s_i. -/
theorem pt (p q i : Nat) (hi : i < p) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    K.add (sA K p q u v σ i) (K.mul (sg K (q + 1)) (K.add (sF K q u v σ i) (sE K q u v σ i)))
      = K.add (K.add (K.mul (sg K (q + 1)) (sF K q u v σ (i + 1))) (sB K q u v σ i))
          (K.mul (sg K (q + 1)) (sT K p q u v σ i)) := by
  have P := piece K p q i hi u v σ hl
  have cc := SimpRevCob.sg_sq K (q + 1)
  show K.add (K.mul (sg K (i * (q + 1))) (sum (toSemi K) (term K i q u v σ) (rng (p + q + 1))))
      (K.mul (sg K (q + 1)) (K.add (K.mul (sg K (i * (q + 1))) (fr K q u v σ i))
        (K.mul (sg K (i * (q + 1))) (K.add (e0 K q u v σ i) (e1 K q u v σ i)))))
    = K.add (K.add (K.mul (sg K (q + 1)) (K.mul (sg K ((i + 1) * (q + 1))) (fr K q u v σ (i + 1))))
        (K.mul (sg K (i * (q + 1))) (bb K q u v σ i)))
        (K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (tt K p q u v σ i)))
  rw [s_succ K i q]
  calc _ = K.mul (sg K (i * (q + 1))) (K.add (sum (toSemi K) (term K i q u v σ) (rng (p + q + 1)))
          (K.mul (sg K (q + 1)) (K.add (K.add (fr K q u v σ i) (e0 K q u v σ i)) (e1 K q u v σ i)))) := by lib_ring
    _ = K.mul (sg K (i * (q + 1))) (K.add (K.add (fr K q u v σ (i + 1)) (bb K q u v σ i))
          (K.mul (sg K (q + 1)) (tt K p q u v σ i))) := by rw [P]
    _ = K.add (K.add (K.mul (K.mul (sg K (i * (q + 1))) (fr K q u v σ (i + 1))) K.one)
          (K.mul (sg K (i * (q + 1))) (bb K q u v σ i)))
          (K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (tt K p q u v σ i))) := by lib_ring
    _ = K.add (K.add (K.mul (K.mul (sg K (i * (q + 1))) (fr K q u v σ (i + 1))) (K.mul (sg K (q + 1)) (sg K (q + 1))))
          (K.mul (sg K (i * (q + 1))) (bb K q u v σ i)))
          (K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (tt K p q u v σ i))) := by rw [cc]
    _ = _ := by lib_ring

/-- **the assembly** (b2b-4). -/
theorem tele (p q : Nat) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    K.add (K.add (cob K (p + q) (cup1 K p q u v) σ)
        (K.mul (sg K (p * (q + 1))) (K.mul (sg K (q + 1)) (sum (toSemi K) (sE K q u v σ) (rng p)))))
        (K.mul (sg K (q + 1)) (K.add (e0 K q u v σ p) (e1 K q u v σ p)))
      = K.add (cup1 K (p + 1) q (cob K (p + 1) u) v σ)
          (K.mul (sg K (p * (q + 1))) (sum (toSemi K) (sB K q u v σ) (rng p))) := by
  -- the summed piece identities
  have hsum : sum (toSemi K) (fun i => K.add (sA K p q u v σ i)
        (K.mul (sg K (q + 1)) (K.add (sF K q u v σ i) (sE K q u v σ i)))) (rng p)
      = sum (toSemi K) (fun i => K.add (K.add (K.mul (sg K (q + 1)) (sF K q u v σ (i + 1))) (sB K q u v σ i))
          (K.mul (sg K (q + 1)) (sT K p q u v σ i))) (rng p) :=
    sum_ext_lt K _ _ p (fun i hi => pt K p q i hi u v σ hl)
  have H : K.add (sum (toSemi K) (sA K p q u v σ) (rng p))
        (K.mul (sg K (q + 1)) (K.add (sum (toSemi K) (sF K q u v σ) (rng p)) (sum (toSemi K) (sE K q u v σ) (rng p))))
      = K.add (K.add (K.mul (sg K (q + 1)) (sum (toSemi K) (fun i => sF K q u v σ (i + 1)) (rng p)))
          (sum (toSemi K) (sB K q u v σ) (rng p)))
          (K.mul (sg K (q + 1)) (sum (toSemi K) (sT K p q u v σ) (rng p))) := by
    have L := (LibSum.sum_add (toSemi K) (sA K p q u v σ)
        (fun i => K.mul (sg K (q + 1)) (K.add (sF K q u v σ i) (sE K q u v σ i))) (rng p)).trans
      (congrArg (K.add (sum (toSemi K) (sA K p q u v σ) (rng p)))
        ((LibSum.mul_sum (toSemi K) (sg K (q + 1)) (fun i => K.add (sF K q u v σ i) (sE K q u v σ i)) (rng p)).symm.trans
          (congrArg (K.mul (sg K (q + 1))) (LibSum.sum_add (toSemi K) (sF K q u v σ) (sE K q u v σ) (rng p)))))
    have Rr := (LibSum.sum_add (toSemi K)
        (fun i => K.add (K.mul (sg K (q + 1)) (sF K q u v σ (i + 1))) (sB K q u v σ i))
        (fun i => K.mul (sg K (q + 1)) (sT K p q u v σ i)) (rng p)).trans
      (congr (congrArg K.add ((LibSum.sum_add (toSemi K) (fun i => K.mul (sg K (q + 1)) (sF K q u v σ (i + 1)))
            (sB K q u v σ) (rng p)).trans
          (congrArg (fun x => K.add x (sum (toSemi K) (sB K q u v σ) (rng p)))
            (LibSum.mul_sum (toSemi K) (sg K (q + 1)) (fun i => sF K q u v σ (i + 1)) (rng p)).symm)))
        (LibSum.mul_sum (toSemi K) (sg K (q + 1)) (sT K p q u v σ) (rng p)).symm)
    exact L.symm.trans (hsum.trans Rr)
  have Tl : K.add (sum (toSemi K) (fun i => sF K q u v σ (i + 1)) (rng p)) (sF K q u v σ 0)
      = K.add (sum (toSemi K) (sF K q u v σ) (rng p)) (K.mul (sg K (p * (q + 1))) (fr K q u v σ p)) :=
    tele_add K (sF K q u v σ) p
  have h0 : sF K q u v σ 0 = K.zero := mul_zero K _
  have hcup : cup1 K (p + 1) q (cob K (p + 1) u) v σ
      = K.mul (K.mul (sg K (p * (q + 1))) (sg K (q + 1)))
          (K.add (sum (toSemi K) (sT K p q u v σ) (rng p))
            (K.mul (sg K (p * (q + 1))) (K.add (K.add (fr K q u v σ p) (e0 K q u v σ p)) (e1 K q u v σ p)))) := by
    show K.mul (sg K ((p + 1) * (q + 1))) (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1)))
        (K.mul (cob K (p + 1) u (front i q σ)) (v (mid i q σ)))) (rng (p + 1))) = _
    rw [LibSum.sum_ext (toSemi K) _ (sT K p q u v σ) (fun i => congrArg (K.mul (sg K (i * (q + 1))))
        (cob_mul K p q u v σ i)), sum_rng_succ (toSemi K) _ p, s_succ K p q]
    show K.mul _ (K.add _ (K.mul (sg K (p * (q + 1))) (tt K p q u v σ p))) = _
    rw [tt_p K p q u v σ]
  rw [SimpCup1D.swap K p q u v σ, hcup]
  exact alg K _ _ _ _ _ _ _ _ _ _ _ _ (SimpRevCob.sg_sq K (p * (q + 1))) H Tl h0

end SimpCup1T

#print axioms SimpCup1T.s_succ
#print axioms SimpCup1T.cob_mul
#print axioms SimpCup1T.tt_p
#print axioms SimpCup1T.tele_add
#print axioms SimpCup1T.alg
#print axioms SimpCup1T.pt
#print axioms SimpCup1T.tele
