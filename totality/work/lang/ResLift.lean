/-
  lang/ResLift — lifting a Bezout relation from the residue field (TowerExists step T1, level-0 state of
  lang/HenselDegSeq). Given a ring map φ : S → F with a section σ (φ ∘ σ = id) and an explicit description of its
  kernel (φ x = 0 ⇒ x = m d + H t, with d, t computed by kd), a Bezout relation a φ(G1) + b φ(G2) = 1 over F
  (coefficient lists) gives, for A = σ(a), B = σ(b),
      A G1 + B G2 = 1 + m D + H T        in polRing over S,
  with D, T computed coefficientwise by kd. For S = ℤ[y], F = 𝔽_ℓ[y]/(H̄) this is the hb field of HenselDegSeq.DSt.
    RedHom              φ, σ, m, H, kd and their laws
    coef_map, map_sec   coefficients of mapped lists; φ(σ(a)) = a
    map_addR, map_negR, map_mulR      φ commutes with the list operations, coefficientwise
    kerL                a list with coefficients in ker φ is m D + H T coefficientwise
    mk_neg              mk is compatible with negation
    lift_alg            X − 1 = Y ⇒ X = 1 + Y in any commutative ring
    lift_bezout         the lifted Bezout relation in polRing over S
  Lean 4 core plus lang/ResField; proofs by hand (lib_ring), no axioms.
-/
import lang.ResField

namespace ResLift

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal add_congr neg_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_scal)

/-- a reduction map with a section and an explicit kernel. -/
structure RedHom {S F : Type} (K : CRing S) (K' : CRing F) where
  φ : S → F
  map_add : ∀ x y, φ (K.add x y) = K'.add (φ x) (φ y)
  map_mul : ∀ x y, φ (K.mul x y) = K'.mul (φ x) (φ y)
  map_neg : ∀ x, φ (K.neg x) = K'.neg (φ x)
  map_zero : φ K.zero = K'.zero
  map_one : φ K.one = K'.one
  σ : F → S
  sec : ∀ y, φ (σ y) = y
  m : S
  H : S
  kd : S → S × S
  kd_spec : ∀ x, φ x = K'.zero → x = K.add (K.mul m (kd x).1) (K.mul H (kd x).2)

/-- X − 1 = Y ⇒ X = 1 + Y. -/
theorem lift_alg {S : Type} (P : CRing S) (X Y : S) (h : P.add X (P.neg P.one) = Y) : X = P.add P.one Y := by
  subst h
  lib_ring

section
variable {S F : Type} (K : CRing S) (K' : CRing F) (Φ : RedHom K K')

theorem coef_map : ∀ (l : List S) (i : Nat), coef K' (l.map Φ.φ) i = Φ.φ (coef K l i)
  | [], _ => Φ.map_zero.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_map l i

theorem map_sec : ∀ a : List F, (a.map Φ.σ).map Φ.φ = a
  | [] => rfl
  | y :: a => by
    show Φ.φ (Φ.σ y) :: (a.map Φ.σ).map Φ.φ = y :: a
    rw [Φ.sec, map_sec a]

theorem map_addR (p q : List S) : Ext K' ((addR K p q).map Φ.φ) (addR K' (p.map Φ.φ) (q.map Φ.φ)) := fun i => by
  rw [coef_map, coef_add, coef_add, coef_map, coef_map, Φ.map_add]

theorem map_negR (p : List S) : Ext K' ((negR K p).map Φ.φ) (negR K' (p.map Φ.φ)) := fun i => by
  rw [coef_map, coef_neg, coef_neg, coef_map, Φ.map_neg]

theorem map_mulR (q : List S) : ∀ (p : List S) (i : Nat),
    Φ.φ (coef K (mulR K p q) i) = coef K' (mulR K' (p.map Φ.φ) (q.map Φ.φ)) i
  | [], _ => Φ.map_zero
  | a :: p, i => by
    show Φ.φ (coef K (addR K (scal K a q) (K.zero :: mulR K p q)) i)
      = coef K' (addR K' (scal K' (Φ.φ a) (q.map Φ.φ)) (K'.zero :: mulR K' (p.map Φ.φ) (q.map Φ.φ))) i
    rw [coef_add, coef_add, coef_scal, coef_scal, Φ.map_add, Φ.map_mul, coef_map]
    cases i with
    | zero =>
      show K'.add _ (Φ.φ K.zero) = K'.add _ K'.zero
      rw [Φ.map_zero]
    | succ j =>
      show K'.add _ (Φ.φ (coef K (mulR K p q) j)) = K'.add _ (coef K' (mulR K' (p.map Φ.φ) (q.map Φ.φ)) j)
      rw [map_mulR q p j]

/-- **the kernel, coefficientwise**: a list whose coefficients map to 0 is m D + H T. -/
theorem kerL : ∀ E : List S, (∀ i, Φ.φ (coef K E i) = K'.zero) →
    Ext K E (addR K (scal K Φ.m (E.map fun x => (Φ.kd x).1)) (scal K Φ.H (E.map fun x => (Φ.kd x).2)))
  | [], _ => fun _ => rfl
  | x :: E, h => fun i => match i with
    | 0 => by
      show x = coef K (addR K (scal K Φ.m ((Φ.kd x).1 :: E.map fun x => (Φ.kd x).1))
        (scal K Φ.H ((Φ.kd x).2 :: E.map fun x => (Φ.kd x).2))) 0
      rw [coef_add]
      exact Φ.kd_spec x (h 0)
    | j + 1 => by
      show coef K E j = coef K (addR K (scal K Φ.m ((Φ.kd x).1 :: E.map fun x => (Φ.kd x).1))
        (scal K Φ.H ((Φ.kd x).2 :: E.map fun x => (Φ.kd x).2))) (j + 1)
      rw [coef_add]
      have t := kerL E (fun k => h (k + 1)) j
      rw [coef_add] at t
      exact t

variable (Z : ZTest K)

theorem mk_neg (l : List S) : mk K Z (negR K l) = (polRing K Z).neg (mk K Z l) :=
  mk_eq K Z _ _ (neg_congr K _ _ (ext_symm K _ _ (ext_mk K Z l)))

/-- **the lifted Bezout relation**: from a φ(G1) + b φ(G2) = 1 over F, with A = σ(a), B = σ(b),
  A G1 + B G2 = 1 + m D + H T in polRing over S (D, T computed by kd). -/
theorem lift_bezout (a b : List F) (G1 G2 : List S)
    (hB : Ext K' (addR K' (mulR K' a (G1.map Φ.φ)) (mulR K' b (G2.map Φ.φ))) [K'.one]) :
    (polRing K Z).add ((polRing K Z).mul (mk K Z (a.map Φ.σ)) (mk K Z G1))
        ((polRing K Z).mul (mk K Z (b.map Φ.σ)) (mk K Z G2))
      = (polRing K Z).add (polRing K Z).one ((polRing K Z).add
          ((polRing K Z).mul (mk K Z [Φ.m]) (mk K Z ((addR K (addR K (mulR K (a.map Φ.σ) G1) (mulR K (b.map Φ.σ) G2))
            (negR K [K.one])).map fun x => (Φ.kd x).1)))
          ((polRing K Z).mul (mk K Z [Φ.H]) (mk K Z ((addR K (addR K (mulR K (a.map Φ.σ) G1) (mulR K (b.map Φ.σ) G2))
            (negR K [K.one])).map fun x => (Φ.kd x).2)))) := by
  have hz : ∀ i, Φ.φ (coef K (addR K (addR K (mulR K (a.map Φ.σ) G1) (mulR K (b.map Φ.σ) G2)) (negR K [K.one])) i)
      = K'.zero := fun i => by
    rw [coef_add, coef_add, coef_neg, Φ.map_add, Φ.map_add, Φ.map_neg, map_mulR K K' Φ G1, map_mulR K K' Φ G2,
      map_sec K K' Φ a, map_sec K K' Φ b, ← coef_add, hB i]
    have one1 : Φ.φ (coef K [K.one] i) = coef K' [K'.one] i := by
      cases i with
      | zero => exact Φ.map_one
      | succ j =>
        show Φ.φ K.zero = K'.zero
        exact Φ.map_zero
    rw [one1, K'.add_neg]
  have hk := kerL K K' Φ _ hz
  apply lift_alg (polRing K Z)
  rw [← mk_scal, ← mk_scal, ← mk_add, ← mk_mul, ← mk_mul, ← mk_add,
    show (polRing K Z).one = mk K Z [K.one] from rfl, ← mk_neg, ← mk_add]
  exact mk_eq K Z _ _ hk

end

end ResLift

#print axioms ResLift.lift_alg
#print axioms ResLift.coef_map
#print axioms ResLift.map_sec
#print axioms ResLift.map_addR
#print axioms ResLift.map_negR
#print axioms ResLift.map_mulR
#print axioms ResLift.kerL
#print axioms ResLift.mk_neg
#print axioms ResLift.lift_bezout
