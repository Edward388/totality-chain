/-
  bsd/PropK9.lean — BSD goal T39F-E1c-1d (iv): the chord case of the agreement of the addition law of LawTup9 with
  AffAddK over K = ℚ[t]/(g), NF g. For affine points (x1, y1), (x2, y2) of the curve with x1 ≠ x2, the slope
  λ = (y2 − y1)/(x2 − x1) exists in K (bsd/KInv) and the law's value [X3 : Y3 : Z3] is proportional to [x3 : y3 : 1]
  (PropK): from LawOn9.chord9, Nx = x3·d², Ny = y3·d³ and cancellation of d² and d³ in the domain K (bsd/KDom).
    cancel      in a commutative ring without zero divisors, u·d = v·d with d ≠ 0 gives u = v
    pick3, prop_pick, nth_pick, propK_of     proportionality of (xZ, yZ, Z) and (x, y, 1), as PropK
    chord_prop  the chord case
  Lean 4 core plus bsd/LawOn9, bsd/KInv. Proofs by hand.
-/
import bsd.LawOn9
import bsd.KInv

namespace PropK9
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup9

section Gen
variable {R : Type} (K : CRing R)

/-- **Cancellation** in a commutative ring without zero divisors. -/
theorem cancel (hdom : ∀ a b, K.mul a b = K.zero → a = K.zero ∨ b = K.zero) (d u v : R) (hd : d ≠ K.zero)
    (h : K.mul u d = K.mul v d) : u = v := by
  have e : K.mul d (K.add u (K.neg v)) = K.zero := by
    have e1 : K.mul d (K.add u (K.neg v)) = K.add (K.mul u d) (K.neg (K.mul v d)) := by lib_ring
    rw [e1, h]
    exact K.add_neg _
  cases hdom d _ e with
  | inl h0 => exact (hd h0).elim
  | inr h0 =>
    calc u = K.add (K.add u (K.neg v)) v := by lib_ring
      _ = K.add K.zero v := by rw [h0]
      _ = v := K.zero_add v

theorem sq_ne (hdom : ∀ a b, K.mul a b = K.zero → a = K.zero ∨ b = K.zero) (d e : R) (hd : d ≠ K.zero)
    (he : e ≠ K.zero) : K.mul d e ≠ K.zero := fun h =>
  match hdom d e h with
  | Or.inl h' => hd h'
  | Or.inr h' => he h'

/-- Entries a, b, c, then z. -/
def pick3 (z a b c : R) : Nat → R
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => z

/-- (xZ, yZ, Z) and (x, y, 1) are proportional. -/
theorem prop_pick (x y Z : R) : ∀ i j,
    K.mul (pick3 K.zero (K.mul x Z) (K.mul y Z) Z i) (pick3 K.zero x y K.one j)
      = K.mul (pick3 K.zero (K.mul x Z) (K.mul y Z) Z j) (pick3 K.zero x y K.one i)
  | 0, 0 => by
    show K.mul (K.mul x Z) (x) = K.mul (K.mul x Z) (x)
    lib_ring
  | 0, 1 => by
    show K.mul (K.mul x Z) (y) = K.mul (K.mul y Z) (x)
    lib_ring
  | 0, 2 => by
    show K.mul (K.mul x Z) (K.one) = K.mul (Z) (x)
    lib_ring
  | 0, j + 3 => by
    show K.mul (K.mul x Z) (K.zero) = K.mul (K.zero) (x)
    lib_ring
  | 1, 0 => by
    show K.mul (K.mul y Z) (x) = K.mul (K.mul x Z) (y)
    lib_ring
  | 1, 1 => by
    show K.mul (K.mul y Z) (y) = K.mul (K.mul y Z) (y)
    lib_ring
  | 1, 2 => by
    show K.mul (K.mul y Z) (K.one) = K.mul (Z) (y)
    lib_ring
  | 1, j + 3 => by
    show K.mul (K.mul y Z) (K.zero) = K.mul (K.zero) (y)
    lib_ring
  | 2, 0 => by
    show K.mul (Z) (x) = K.mul (K.mul x Z) (K.one)
    lib_ring
  | 2, 1 => by
    show K.mul (Z) (y) = K.mul (K.mul y Z) (K.one)
    lib_ring
  | 2, 2 => by
    show K.mul (Z) (K.one) = K.mul (Z) (K.one)
    lib_ring
  | 2, j + 3 => by
    show K.mul (Z) (K.zero) = K.mul (K.zero) (K.one)
    lib_ring
  | i + 3, 0 => by
    show K.mul (K.zero) (x) = K.mul (K.mul x Z) (K.zero)
    lib_ring
  | i + 3, 1 => by
    show K.mul (K.zero) (y) = K.mul (K.mul y Z) (K.zero)
    lib_ring
  | i + 3, 2 => by
    show K.mul (K.zero) (K.one) = K.mul (Z) (K.zero)
    lib_ring
  | i + 3, j + 3 => by
    show K.mul (K.zero) (K.zero) = K.mul (K.zero) (K.zero)
    lib_ring

end Gen

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem nth_pick (a b c : Kt g) : ∀ i, nthD [a.1, b.1, c.1] i [] = (pick3 (CRing.zero KR) a b c i).1
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem propK_of (a b c x y z : Kt g)
    (h : ∀ i j, CRing.mul KR (pick3 (CRing.zero KR) a b c i) (pick3 (CRing.zero KR) x y z j)
      = CRing.mul KR (pick3 (CRing.zero KR) a b c j) (pick3 (CRing.zero KR) x y z i)) :
    PropK g [a.1, b.1, c.1] [x.1, y.1, z.1] := fun i j => by
  rw [nth_pick g n hg hg1 a b c i, nth_pick g n hg hg1 a b c j, nth_pick g n hg hg1 x y z i,
    nth_pick g n hg hg1 x y z j]
  exact congrArg Subtype.val (h i j)

theorem dom_K (hnf : NF g) (a b : Kt g) (h : CRing.mul KR a b = CRing.zero KR) :
    a = CRing.zero KR ∨ b = CRing.zero KR :=
  match KDom.dom g n hg hg1 hnf a b h with
  | Or.inl h' => Or.inl (Subtype.ext h')
  | Or.inr h' => Or.inr (Subtype.ext h')

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The chord case**: x1 ≠ x2 on the curve ⇒ the slope exists and the law's value is proportional to the
  chord-formula point [x3 : y3 : 1]. -/
theorem chord_prop (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y1) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x1) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y1))) (CRing.neg KR (CRing.mul KR (x1) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x1)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR)
    (h2 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y2) (y2)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x2) (y2)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y2))) (CRing.neg KR (CRing.mul KR (x2) (CRing.mul KR (x2) (x2))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x2) (x2))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x2)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR)
    (hne : x1.1 ≠ x2.1) :
    ∃ lam : QP, KElt g lam ∧ kmul g lam (kadd g x2.1 (kneg g x1.1)) = kadd g y2.1 (kneg g y1.1) ∧
      PropK g [evalK g (tupX3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g],
        evalK g (tupY3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g],
        evalK g (tupZ3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g]]
        [kadd g (kadd g (kadd g (kadd g (kmul g lam lam) (kmul g (kofInt g E.a1) lam)) (kneg g (kofInt g E.a2)))
          (kneg g x1.1)) (kneg g x2.1),
         kadd g (kadd g (kneg g (kmul g (kadd g lam (kofInt g E.a1))
            (kadd g (kadd g (kadd g (kadd g (kmul g lam lam) (kmul g (kofInt g E.a1) lam)) (kneg g (kofInt g E.a2)))
              (kneg g x1.1)) (kneg g x2.1))))
          (kneg g (kadd g y1.1 (kneg g (kmul g lam x1.1))))) (kneg g (kofInt g E.a3)),
         kone g] := by
  obtain ⟨X, Y, Z, hX1, hY1, hZ1, hx, hy⟩ := LawOn9.chord9 g n hg hg1 E x1 y1 x2 y2 h1 h2
  have hdom := dom_K g n hg hg1 hnf
  have hD : CRing.add KR (x2) (CRing.neg KR (x1)) ≠ CRing.zero KR := fun h0 => by
    have e : x2 = x1 := by
      calc x2 = CRing.add KR (CRing.add KR (x2) (CRing.neg KR (x1))) x1 := by lib_ring
        _ = CRing.add KR (CRing.zero KR) x1 := by rw [h0]
        _ = x1 := (kRing g n hg hg1).zero_add x1
    exact hne (congrArg Subtype.val e).symm
  have hval : (CRing.add KR (x2) (CRing.neg KR (x1))).1 ≠ [] := fun h0 => hD (Subtype.ext h0)
  obtain ⟨di, hdi⟩ := KInv.inv_ex g n hg hg1 hnf _ hval
  have hLex : ∃ L : Kt g, CRing.mul KR L (CRing.add KR (x2) (CRing.neg KR (x1))) = CRing.add KR y2 (CRing.neg KR y1) :=
    ⟨CRing.mul KR di (CRing.add KR y2 (CRing.neg KR y1)), by
      calc CRing.mul KR (CRing.mul KR di (CRing.add KR y2 (CRing.neg KR y1))) (CRing.add KR (x2) (CRing.neg KR (x1)))
          = CRing.mul KR (CRing.mul KR di (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.add KR y2 (CRing.neg KR y1)) := by lib_ring
        _ = CRing.mul KR (CRing.one KR) (CRing.add KR y2 (CRing.neg KR y1)) := by rw [hdi]
        _ = CRing.add KR y2 (CRing.neg KR y1) := (kRing g n hg hg1).one_mul _⟩
  obtain ⟨L, hL⟩ := hLex
  have hNx : CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (y2) (CRing.neg KR (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)) (x2)) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x2))) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) := by
    rw [← hL]
    lib_ring
  have hNy : CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.add KR (x2) (CRing.neg KR (x1))))) (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (y2) (CRing.neg KR (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)) (x2)) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1))))))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.mul KR (y1) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (x1)))) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1))))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (CRing.mul KR (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (L) ((kofIntK g n hg hg1 (aρ E 0)))) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x2))))) (CRing.neg KR (CRing.add KR (y1) (CRing.neg KR (CRing.mul KR (L) (x1)))))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 2))))) (CRing.mul KR (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.add KR (x2) (CRing.neg KR (x1)))) := by
    rw [← hL]
    lib_ring
  have hD2 := sq_ne KR hdom _ _ hD hD
  have hD3 := sq_ne KR hdom _ _ hD2 hD
  have hXe : X = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x2))) Z := cancel KR hdom _ _ _ hD2 (by rw [hx, hNx]; lib_ring)
  have hYe : Y = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (L) ((kofIntK g n hg hg1 (aρ E 0)))) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x2))))) (CRing.neg KR (CRing.add KR (y1) (CRing.neg KR (CRing.mul KR (L) (x1)))))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 2))))) Z := cancel KR hdom _ _ _ hD3 (by rw [hy, hNy]; lib_ring)
  refine ⟨L.1, L.2, congrArg Subtype.val hL, ?_⟩
  rw [← hX1, ← hY1, ← hZ1, hXe, hYe]
  exact propK_of g n hg hg1 _ _ _ _ _ (CRing.one KR) (prop_pick KR _ _ Z)

end
end PropK9

#print axioms PropK9.cancel
#print axioms PropK9.sq_ne
#print axioms PropK9.pick3
#print axioms PropK9.prop_pick
#print axioms PropK9.nth_pick
#print axioms PropK9.propK_of
#print axioms PropK9.dom_K
#print axioms PropK9.chord_prop
