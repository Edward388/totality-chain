/-
  lang/LevelK — open compact level subgroups of GL_n(A_F,fin) (rung L4c of the LGL statement, on lang/AdeleQ).
  For F = ℚ[x]/(f) the order ℤ[x]/(f) gives Ô = Ẑ[x]/(f) ⊂ A_F,fin (coordinates in Ẑ in the basis 1, x, …).
  K(N) = { g ∈ GL_n(Ô) : g ≡ 1 (mod N) } is open compact, and every open compact subgroup contains some K(N), so
  "right invariant under some K(N)" is the usual smoothness at the finite places.
    InZhat a            the finite adele a = x/D lies in Ẑ: x = D y for some y ∈ Ẑ
    CongZhat N a b      a ≡ b (mod N Ẑ): a − b = N y for some y ∈ Ẑ (a, b finite adeles)
    finPart, deltaA     the finite coordinate t of an entry; the finite part of the identity entry
    InKN F n N g        g ∈ GL_n(A_F) with real part the identity (K(N) ⊂ GL_n(A_F,fin)), every finite coordinate
                        of every entry in Ẑ and ≡ δ_ij·[t = 0] (mod N)
  Lean 4 core plus lang/AdeleQ; definitions, no axioms.
-/
import lang.AdeleQ

namespace LevelK

open NumField AdeleQ

/-- the finite adele a = x/(d + 1) is in Ẑ: x = (d + 1) y in Ẑ for some y ∈ Ẑ. -/
def InZhat (a : Afin) : Prop :=
  Exists fun y : Nat → Int => IsZhat y ∧ ZhatEq a.2 (fun m => Int.ofNat (a.1 + 1) * y m)

/-- a ≡ b (mod N Ẑ) for finite adeles: a − b = N y with y ∈ Ẑ, i.e. (D_b x_a − D_a x_b) = D_a D_b N y in Ẑ. -/
def CongZhat (N : Nat) (a b : Afin) : Prop :=
  Exists fun y : Nat → Int => IsZhat y ∧
    ZhatEq (fun m => Int.ofNat (b.1 + 1) * a.2 m - Int.ofNat (a.1 + 1) * b.2 m)
      (fun m => Int.ofNat ((a.1 + 1) * (b.1 + 1) * N) * y m)

/-- the finite part of the coordinate t of an element of A_F. -/
def finPart (x : AdF) (t : Nat) : Afin := (coord x t).2

/-- the finite part of the coordinate t of the (i, j) entry of the identity: 1 when i = j and t = 0. -/
def deltaA (i j t : Nat) : Afin := if i == j && t == 0 then afQ 1 0 else afQ 0 0

/-- **g ∈ K(N)**: g ∈ GL_n(A_F), its real part is the identity (K(N) is a subgroup of GL_n(A_F,fin)), and every
  finite coordinate of every entry lies in Ẑ and is congruent to the identity mod N. -/
def InKN (F : NF) (n N : Nat) (g : MatA) : Prop :=
  InGL F n g ∧ ∀ i j t : Nat, i < n → j < n → t < degZ F.f →
    RealEq (coord (entA F g i j) t).1 (LibCauchy.constS (if i == j && t == 0 then LibRat.ratR.one else LibRat.ratR.zero)) ∧
    InZhat (finPart (entA F g i j) t) ∧ CongZhat N (finPart (entA F g i j) t) (deltaA i j t)

/-- right translation g ↦ g k on GL_n(A_F). -/
def rmul (F : NF) (n : Nat) (g k : MatA) : MatA := mmA F n g k

/-- **φ is right K(N)-invariant** (values in any type V with an equality E). -/
def RightInv {V : Type} (E : V → V → Prop) (F : NF) (n N : Nat) (φ : MatA → V) : Prop :=
  ∀ g k : MatA, InGL F n g → InKN F n N k → E (φ (rmul F n g k)) (φ g)

end LevelK

#print axioms LevelK.InZhat
#print axioms LevelK.CongZhat
#print axioms LevelK.finPart
#print axioms LevelK.deltaA
#print axioms LevelK.InKN
#print axioms LevelK.rmul
#print axioms LevelK.RightInv
