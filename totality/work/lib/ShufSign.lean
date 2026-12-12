/-
  lib/ShufSign.lean — T46 shared library: signs and number of shuffles, and the Eilenberg–Zilber pull-back
  (agent1 SC S4e, Künneth). The sign of a shuffle is (−1)^(number of pairs: a false step before a true step).
    ntrue, ssg                       number of true steps, the shuffle sign
    ssg_idw                          the identity shuffle has sign 1
    sh_length                        there are C(n, p) Bool lists of length n with p entries true
    ezp, ez_cross                    EZ^*θ(a, b) = Σ_w sgn(w) θ(walk_w(a, b)); EZ^*(φ × ψ) = φ(a) ψ(b) for normalized φ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWEZ
import lib.Binom

namespace LibShufSign
open DetChain LibRing LibSum SimpCup SimpCob LibCrossProd LibNormCochain LibShufPath LibAWEZ

def ntrue : List Bool → Nat
  | [] => 0
  | true :: w => ntrue w + 1
  | false :: w => ntrue w

variable {R : Type} (K : CRing R)

/-- the sign of a shuffle: each false step is passed by the true steps after it. -/
def ssg : List Bool → R
  | [] => K.one
  | true :: w => ssg w
  | false :: w => K.mul (sg K (ntrue w)) (ssg w)

theorem ntrue_falses : ∀ q, ntrue (falses q) = 0
  | 0 => rfl
  | q + 1 => ntrue_falses q

theorem ssg_falses : ∀ q, ssg K (falses q) = K.one
  | 0 => rfl
  | q + 1 => by
    show K.mul (sg K (ntrue (falses q))) (ssg K (falses q)) = K.one
    rw [ntrue_falses, ssg_falses q]
    show K.mul K.one K.one = K.one
    lib_ring

theorem ssg_idw : ∀ p q, ssg K (idw p q) = K.one
  | 0, q => ssg_falses K q
  | p + 1, q => ssg_idw p q

theorem len_app {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add m.length).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_app l m, succ_add' l.length m.length]

theorem len_map {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map g l)

/-- the number of shuffles is a binomial coefficient. -/
theorem sh_length : ∀ n p, (sh n p).length = LibBinom.C n p
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    show ((sh n 0).map (List.cons false)).length = 1
    rw [len_map, sh_length n 0, LibBinom.C_zero_right]
  | n + 1, p + 1 => by
    show ((sh n p).map (List.cons true) ++ (sh n (p + 1)).map (List.cons false)).length
      = LibBinom.C n p + LibBinom.C n (p + 1)
    rw [len_app, len_map, len_map, sh_length n p, sh_length n (p + 1)]

variable (pr : Nat → Nat → Nat)

/-- the Eilenberg–Zilber pull-back of a cochain θ on X × Y, evaluated on (a, b). -/
def ezp (p q : Nat) (θ : List Nat → R) (a b : List Nat) : R :=
  sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr a b w))) (sh (p + q) p)

/-- **EZ^*(φ × ψ) = φ ⊗ ψ** on normalized cochains. -/
theorem ez_cross (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)
    (p q : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat)
    (ha : a.length = p) (hb : b.length = q) :
    ezp K pr p q (cross K p1 p2 p φ ψ) (x :: a) (y :: b) = K.mul (φ (x :: a)) (ψ (y :: b)) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) w))) (sh (p + q) p) = _
  rw [aw_ez pr p1 p2 hp1 hp2 K p q (ssg K) φ ψ hφ x a y b ha hb, ssg_idw]
  lib_ring

end LibShufSign

#print axioms LibShufSign.ssg_idw
#print axioms LibShufSign.sh_length
#print axioms LibShufSign.ez_cross
