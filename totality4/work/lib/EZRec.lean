/-
  lib/EZRec.lean — T46 shared library: the first-step recursion of the Eilenberg–Zilber pull-back
  (agent1 SC S4e, Künneth). With v = pr x y and θ_v τ = θ(v :: τ):
    ntrue_shuf                       a (p, q)-shuffle has p true steps
    sum_sh_ext                       sums over (p, q)-shuffles only see the values on shuffles
    ez_rec                           EZ^*θ(x::a, y::b) = EZ^*θ_v(a, y::b) + (−1)^(p+1) EZ^*θ_v(x::a, b)   (p+1, q+1)
    ez_rec_p0, ez_rec_q0             the edge cases p = 0 and q = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShufSign
import lib.ConeVertex

namespace LibEZRec
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign LibConeVertex

theorem ntrue_shuf : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ntrue w = p
  | _, _, _, Shuf.nil => rfl
  | _, _, _, Shuf.t h => congrArg Nat.succ (ntrue_shuf h)
  | _, _, _, Shuf.f (w := w) h => (ntrue_shuf h : ntrue w = _)

variable {R : Type} (K : CRing R)

theorem sum_sh_ext (p q : Nat) (F G : List Bool → R) (h : ∀ w, Shuf p q w → F w = G w) :
    sum (toSemi K) F (sh (p + q) p) = sum (toSemi K) G (sh (p + q) p) := by
  have h0 : sum (toSemi K) (fun w => sub K (F w) (G w)) (sh (p + q) p) = K.zero :=
    sum_sh_zero K p q _ (fun w hw => by show K.add (F w) (K.neg (G w)) = K.zero; rw [h w hw]; lib_ring)
  rw [sum_sub] at h0
  have e : sum (toSemi K) F (sh (p + q) p)
      = K.add (sub K (sum (toSemi K) F (sh (p + q) p)) (sum (toSemi K) G (sh (p + q) p))) (sum (toSemi K) G (sh (p + q) p)) := by
    show _ = K.add (K.add _ (K.neg _)) _
    lib_ring
  rw [e, h0]
  lib_ring

variable (pr : Nat → Nat → Nat)

/-- the first-step recursion of EZ^*. -/
theorem ez_rec (p q : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) :
    ezp K pr (p + 1) (q + 1) θ (x :: a) (y :: b)
      = K.add (ezp K pr p (q + 1) (hc (pr x y) θ) a (y :: b))
          (K.mul (sg K (p + 1)) (ezp K pr (p + 1) q (hc (pr x y) θ) (x :: a) b)) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr (x :: a) (y :: b) w)))
      ((sh (p + 1 + q) p).map (List.cons true) ++ (sh (p + 1 + q) (p + 1)).map (List.cons false)) = _
  rw [sum_append, sum_map, sum_map]
  have e1 : sum (toSemi K) (fun w => K.mul (ssg K (true :: w)) (θ (walk pr (x :: a) (y :: b) (true :: w))))
      (sh (p + 1 + q) p) = ezp K pr p (q + 1) (hc (pr x y) θ) a (y :: b) := by
    rw [succ_add' p q]; rfl
  have e2 : sum (toSemi K) (fun w => K.mul (ssg K (false :: w)) (θ (walk pr (x :: a) (y :: b) (false :: w))))
      (sh (p + 1 + q) (p + 1))
      = sum (toSemi K) (fun w => K.mul (sg K (p + 1)) (K.mul (ssg K w) (hc (pr x y) θ (walk pr (x :: a) b w))))
      (sh (p + 1 + q) (p + 1)) :=
    sum_sh_ext K (p + 1) q _ _ (fun w hw => by
      show K.mul (K.mul (sg K (ntrue w)) (ssg K w)) (θ (pr x y :: walk pr (x :: a) b w)) = _
      rw [ntrue_shuf hw]
      show _ = K.mul (sg K (p + 1)) (K.mul (ssg K w) (θ (pr x y :: walk pr (x :: a) b w)))
      lib_ring)
  rw [e1, e2]
  exact congrArg (K.add _) (mul_sum (toSemi K) _ _ _).symm

theorem ez_rec_p0 (q : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) :
    ezp K pr 0 (q + 1) θ (x :: a) (y :: b) = ezp K pr 0 q (hc (pr x y) θ) (x :: a) b := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr (x :: a) (y :: b) w))) ((sh (0 + q) 0).map (List.cons false)) = _
  rw [sum_map]
  exact sum_sh_ext K 0 q _ _ (fun w hw => by
    show K.mul (K.mul (sg K (ntrue w)) (ssg K w)) (θ (pr x y :: walk pr (x :: a) b w)) = _
    rw [ntrue_shuf hw]
    show _ = K.mul (ssg K w) (θ (pr x y :: walk pr (x :: a) b w))
    show K.mul (K.mul K.one (ssg K w)) _ = _
    lib_ring)

theorem ez_rec_q0 (p : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) :
    ezp K pr (p + 1) 0 θ (x :: a) (y :: b) = ezp K pr p 0 (hc (pr x y) θ) a (y :: b) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr (x :: a) (y :: b) w)))
      ((sh p p).map (List.cons true) ++ (sh p (p + 0 + 1)).map (List.cons false)) = _
  rw [sh_gt p 0, sum_append, sum_map]
  show K.add (sum (toSemi K) (fun w => K.mul (ssg K w) (θ (pr x y :: walk pr a (y :: b) w))) (sh p p)) K.zero = _
  show K.add (sum (toSemi K) (fun w => K.mul (ssg K w) (θ (pr x y :: walk pr a (y :: b) w))) (sh p p)) K.zero
    = sum (toSemi K) (fun w => K.mul (ssg K w) (θ (pr x y :: walk pr a (y :: b) w))) (sh p p)
  lib_ring

end LibEZRec

#print axioms LibEZRec.ntrue_shuf
#print axioms LibEZRec.sum_sh_ext
#print axioms LibEZRec.ez_rec
#print axioms LibEZRec.ez_rec_p0
#print axioms LibEZRec.ez_rec_q0
