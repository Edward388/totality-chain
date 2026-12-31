/-
  lib/QuadCharFF.lean — T46 shared library, cycle 322 (G8): integer-valued quadratic character and exact counts.

  Finite field data (LibFFSum), q − 1 = n + 1 = 2h:
    chi c          0 (c = 0), 1 (c^h = 1), −1 (otherwise)   — Int-valued
    sqrt_count_Z   #{y : y² = c} = 1 + χ(c)   (in Int, not mod p)
    point_count_Z  #{(x, y) : y² = f(x)} = q + Σ_x χ(f(x))
  (SqrtCountFF gives values in K (mod p); here the true count. EulerFF's euler_hard/euler_sq, NoZDBasics.sq_eq_sq.)
  Lean 4 core only, no axioms.
-/
import lib.SqrtCountFF
import lib.NoZDBasics

namespace LibQuadCharFF
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF

variable {R : Type} [DecidableEq R] (K : CRing R)

def chi (h : Nat) (c : R) : Int :=
  cond (decide (c = K.zero)) 0 (cond (decide (pw K c h = K.one)) 1 (-1))

def cntSq (els : List R) (c : R) : Nat := (filt (fun y => decide (K.mul y y = c)) els).length

theorem len_eq_of (l m : List R) (hl : Dist l) (hm : Dist m) (h1 : ∀ x, x ∈ l → x ∈ m) (h2 : ∀ x, x ∈ m → x ∈ l) :
    l.length = m.length := Nat.le_antisymm (sub_len l m hl h1) (sub_len m l hm h2)

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{y : y² = c} = 1 + χ(c).** -/
theorem sqrt_count_Z (c : R) : Int.ofNat (cntSq K els c) = 1 + chi K h c := by
  unfold cntSq chi
  by_cases hc : c = K.zero
  · rw [decide_eq_true hc]
    have : (filt (fun y => decide (K.mul y y = c)) els).length = [K.zero].length :=
      len_eq_of _ _ (dist_filt _ hd) ⟨(fun _ h => nomatch h), trivial⟩
        (fun y hy => by
          have := of_decide_eq_true (mem_filt hy).2
          rw [hc] at this; rw [LibNoZD.sq_zero K hK y this]; exact .head _)
        (fun y hy => by
          cases hy with
          | head => exact filt_mem (hall _) (decide_eq_true (by rw [hc]; lib_ring))
          | tail _ h' => exact nomatch h')
    rw [this]; rfl
  · rw [decide_eq_false hc]
    cases LibEulerFF.euler_pm K hK h10 n hfer h hn c hc with
    | inl e1 =>
      rw [decide_eq_true e1]
      obtain ⟨b, hb⟩ := euler_hard K hK h10 els hd hall n hlen hfer h hn c e1
      have hb0 : b ≠ K.zero := fun e => hc (by rw [← hb, e]; lib_ring)
      have hbb : b ≠ K.neg b := fun e => by
        have : K.mul (castN K 2) b = K.zero := by
          have t : K.mul (castN K 2) b = K.add b (K.neg (K.neg b)) := by lib_ring
          rw [t, ← e]; lib_ring
        cases hK _ _ this with
        | inl e2 => exact LibSqrtFF.two_ne K h10 n hq h hn e2
        | inr e2 => exact hb0 e2
      have hD : Dist [b, K.neg b] := by
        refine ⟨fun x hx e => ?_, ⟨(fun _ h => nomatch h), trivial⟩⟩
        cases hx with
        | head => exact hbb e.symm
        | tail _ h' => exact nomatch h'
      have : (filt (fun y => decide (K.mul y y = c)) els).length = [b, K.neg b].length :=
        len_eq_of _ _ (dist_filt _ hd) hD
          (fun y hy => by
            have := of_decide_eq_true (mem_filt hy).2
            cases LibNoZD.sq_eq_sq K hK y b (by rw [this, hb]) with
            | inl e => rw [e]; exact .head _
            | inr e => rw [e]; exact .tail _ (.head _))
          (fun y hy => by
            cases hy with
            | head => exact filt_mem (hall _) (decide_eq_true hb)
            | tail _ h' =>
              cases h' with
              | head => exact filt_mem (hall _) (decide_eq_true (by rw [← hb]; lib_ring))
              | tail _ h'' => exact nomatch h'')
      rw [this]; rfl
    | inr e2 =>
      have hne : pw K c h ≠ K.one := fun e => LibEulerFF2.neg_ne_one K hK h10 els hd hall n hlen hfer h hn (e2.symm.trans e)
      rw [decide_eq_false hne]
      have : (filt (fun y => decide (K.mul y y = c)) els).length = ([] : List R).length :=
        len_eq_of _ _ (dist_filt _ hd) trivial
          (fun y hy => by
            exfalso
            have := of_decide_eq_true (mem_filt hy).2
            have hy0 : y ≠ K.zero := fun e0 => hc (by rw [← this, e0]; lib_ring)
            have := euler_sq K n hfer h hn y hy0
            rw [of_decide_eq_true (mem_filt hy).2] at this
            exact hne this)
          (fun _ h => nomatch h)
      rw [this]; rfl

theorem cast_sum {A : Type} (f : A → Nat) : ∀ l : List A,
    Int.ofNat (sum natS f l) = sum (toSemi LibInt.intR) (fun a => Int.ofNat (f a)) l
  | [] => rfl
  | a :: l => by
    show Int.ofNat (f a + sum natS f l) = Int.add (Int.ofNat (f a)) (sum (toSemi LibInt.intR) (fun a => Int.ofNat (f a)) l)
    rw [← cast_sum f l]; rfl

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : y² = f(x)} = q + Σ_x χ(f(x))** (over ℤ). -/
theorem point_count_Z (f : R → R) :
    Int.ofNat (sum natS (fun x => cntSq K els (f x)) els)
      = Int.add (Int.ofNat (n + 2)) (sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els) := by
  rw [cast_sum, sum_ext (toSemi LibInt.intR) _ (fun x => Int.add 1 (chi K h (f x)))
    (fun x => sqrt_count_Z K hK h10 els hd hall n hlen hfer hq h hn (f x))]
  rw [show sum (toSemi LibInt.intR) (fun x => Int.add 1 (chi K h (f x))) els
    = Int.add (sum (toSemi LibInt.intR) (fun _ => (1 : Int)) els) (sum (toSemi LibInt.intR) (fun x => chi K h (f x)) els)
    from sum_add (toSemi LibInt.intR) _ _ _]
  congr 1
  rw [← hlen]
  clear hlen hd hall
  induction els with
  | nil => rfl
  | cons a l ih => show Int.add 1 _ = Int.ofNat (l.length + 1); rw [ih]; show Int.ofNat (1 + l.length) = _; rw [Nat.add_comm]

end LibQuadCharFF

#print axioms LibQuadCharFF.sqrt_count_Z
#print axioms LibQuadCharFF.point_count_Z

#print axioms LibQuadCharFF.len_eq_of
#print axioms LibQuadCharFF.cast_sum
