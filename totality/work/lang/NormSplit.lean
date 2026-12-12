/-
  lang/NormSplit — the Trager norm is the product of the conjugates (LGL P2d-0, T4). Let S have a zero test,
  G = h ++ [1] monic of degree n ≥ 1 and separable (a G + c G' = 1). In the universal splitting ring B of G
  (lang/SplitRing, fuel n) with roots b_0, …, b_(n−1) and the evaluations σ_k : S[y]/(G) → B, y ↦ b_k
  (lang/QuotEval), for every g in S[y]/(G)
      φ(N g) = Π_(k<n) σ_k(g)                                                                 (norm_split)
  from φ(N g) det V = Π σ_k(g) det V (lang/NormProd) and det V a unit (lang/SepUnit).
    colsF_congr, cancel_unit, pick, pick_prop, pick_eq, split_root, rootsS, roots_root, roots_unit, norm_split
  Lean 4 core plus lang/SepUnit and lang/NormProd; proofs by hand (lib_ring), no axioms.
-/
import lang.SepUnit
import lang.NormProd

namespace NormSplit

open DetChain DetN
open LibPoly (ev)
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest)
open HenselPoly (derivP)
open PolQuotZ (QT)
open MulMat (colsF)
open NormDvd (pw)
open SplitUnit (Unit)
open SplitRing (SR split_q0 split_chain)
open QuotEval (sigH)
open NormProd (prodT norm_prod)

theorem colsF_congr {R : Type} : ∀ (t : Nat) (F G : Nat → Nat → R), (∀ k, k < t → F k = G k) →
    colsF F t = colsF G t
  | 0, _, _, _ => rfl
  | t + 1, F, G, h => by
    show F 0 :: colsF (fun i => F (i + 1)) t = G 0 :: colsF (fun i => G (i + 1)) t
    rw [h 0 (Nat.zero_lt_succ t), colsF_congr t _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]

theorem cancel_unit {R : Type} (K : CRing R) (x y D : R) (hD : Unit K D) (h : K.mul x D = K.mul y D) : x = y := by
  cases hD with
  | intro w hw =>
    have ex : x = K.mul (K.mul x D) w := by rw [K.mul_assoc, hw, K.mul_comm, K.one_mul]
    have ey : y = K.mul (K.mul y D) w := by rw [K.mul_assoc, hw, K.mul_comm, K.one_mul]
    rw [ex, ey, h]

/-- b_k for k < n, and b_0 beyond. -/
def pick {B : Type} (b : Nat → B) (n k : Nat) : Decidable (k < n) → B
  | isTrue _ => b k
  | isFalse _ => b 0

theorem pick_prop {B : Type} (P : B → Prop) (b : Nat → B) (n k : Nat) (hP : ∀ i, i < n → P (b i)) (h0 : 0 < n) :
    ∀ d : Decidable (k < n), P (pick b n k d)
  | isTrue hk => hP k hk
  | isFalse _ => hP 0 h0

theorem pick_eq {B : Type} (b : Nat → B) (n k : Nat) (hk : k < n) : ∀ d : Decidable (k < n), pick b n k d = b k
  | isTrue _ => rfl
  | isFalse hn => absurd hk hn

variable (S : Type) (KS : CRing S) (Z : ZTest KS) (h0 : S) (hs : List S)

/-- the roots b_i (i < n) are roots of φ(G). -/
theorem split_root (i : Nat) (hi : i < (h0 :: hs).length) :
    ev (SR (h0 :: hs).length S KS Z (h0 :: hs)).L
      (((h0 :: hs) ++ [KS.one]).map (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ.f)
      ((SR (h0 :: hs).length S KS Z (h0 :: hs)).b i) = (SR (h0 :: hs).length S KS Z (h0 :: hs)).L.zero :=
  (RootScale.ev_ext _ _ _ _ (split_q0 (h0 :: hs).length S KS Z (h0 :: hs))).symm.trans
    (SepUnit.chainB _ (SR (h0 :: hs).length S KS Z (h0 :: hs)).b (SR (h0 :: hs).length S KS Z (h0 :: hs)).Q
      (h0 :: hs).length (split_chain (h0 :: hs).length S KS Z (h0 :: hs) (Nat.le_refl _)) i hi i 0
      (Nat.zero_add i)).1

/-- the roots, extended past n. -/
def rootsS (k : Nat) : (SR (h0 :: hs).length S KS Z (h0 :: hs)).T :=
  pick (SR (h0 :: hs).length S KS Z (h0 :: hs)).b (h0 :: hs).length k (Nat.decLt k (h0 :: hs).length)

theorem roots_root (k : Nat) :
    ev (SR (h0 :: hs).length S KS Z (h0 :: hs)).L
      (((h0 :: hs) ++ [KS.one]).map (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ.f)
      (rootsS S KS Z h0 hs k) = (SR (h0 :: hs).length S KS Z (h0 :: hs)).L.zero :=
  pick_prop (fun x => ev (SR (h0 :: hs).length S KS Z (h0 :: hs)).L
      (((h0 :: hs) ++ [KS.one]).map (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ.f) x
      = (SR (h0 :: hs).length S KS Z (h0 :: hs)).L.zero)
    (SR (h0 :: hs).length S KS Z (h0 :: hs)).b (h0 :: hs).length k (split_root S KS Z h0 hs)
    (Nat.zero_lt_succ _) (Nat.decLt k (h0 :: hs).length)

theorem roots_unit (a c : List S)
    (hB : Ext KS (addR KS (mulR KS a ((h0 :: hs) ++ [KS.one])) (mulR KS c (derivP KS ((h0 :: hs) ++ [KS.one]))))
      [KS.one]) :
    Unit (SR (h0 :: hs).length S KS Z (h0 :: hs)).L
      (det (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (h0 :: hs).length
        (colsF (fun k j => pw (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (rootsS S KS Z h0 hs k) j)
          (h0 :: hs).length)) := by
  have e : colsF (fun k j => pw (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (rootsS S KS Z h0 hs k) j)
        (h0 :: hs).length
      = colsF (fun k j => pw (SR (h0 :: hs).length S KS Z (h0 :: hs)).L
          ((SR (h0 :: hs).length S KS Z (h0 :: hs)).b k) j) (h0 :: hs).length :=
    colsF_congr (h0 :: hs).length _ _
      (fun k hk => congrArg (fun x => fun j => pw (SR (h0 :: hs).length S KS Z (h0 :: hs)).L x j)
        (pick_eq _ _ k hk (Nat.decLt k (h0 :: hs).length)))
  rw [e]
  exact SepUnit.split_unit (h0 :: hs).length S KS Z (h0 :: hs) (Nat.le_refl _) a c hB

/-- **N(g) is the product of the conjugates σ_k(g) in the splitting ring.** -/
theorem norm_split (a c : List S)
    (hB : Ext KS (addR KS (mulR KS a ((h0 :: hs) ++ [KS.one])) (mulR KS c (derivP KS ((h0 :: hs) ++ [KS.one]))))
      [KS.one])
    (g : QT KS Z (h0 :: hs)) :
    (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ.f (MulMat.normQ KS Z (h0 :: hs) g)
      = prodT (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (h0 :: hs).length
          (fun k => (sigH KS Z (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ
            (h0 :: hs) (rootsS S KS Z h0 hs k) (roots_root S KS Z h0 hs k)).f g) :=
  cancel_unit _ _ _ _ (roots_unit S KS Z h0 hs a c hB)
    (norm_prod KS Z (SR (h0 :: hs).length S KS Z (h0 :: hs)).L (SR (h0 :: hs).length S KS Z (h0 :: hs)).φ
      (h0 :: hs) (rootsS S KS Z h0 hs) (roots_root S KS Z h0 hs) g)

end NormSplit

#print axioms NormSplit.colsF_congr
#print axioms NormSplit.cancel_unit
#print axioms NormSplit.pick
#print axioms NormSplit.pick_prop
#print axioms NormSplit.pick_eq
#print axioms NormSplit.split_root
#print axioms NormSplit.rootsS
#print axioms NormSplit.roots_root
#print axioms NormSplit.roots_unit
#print axioms NormSplit.norm_split
