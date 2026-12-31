/-
  ym/BoxAff — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, part 3): the quadratic form of a slice as a
  sum of squares of affine functions, and its centre.
    a_fo     the curl of a plaquette with a background is affine in the small coordinates
    a_gt     the first order of a time plaquette is affine in the coordinates of both ends and in the gauge transformation
    Fs       the list of these functions: the time links, the plaquettes at the first time, the plaquettes at the second time
    sq       Σ |f|² over the list = Σ_l |gt|² + (Σ_p |fo|² + Σ_p |fo'|²): the form of ym/ActForm for a = b, without the factor
    box      **the form is Q0(w + c) + r with r ≥ 0; r and, with a gap γ N ≤ Q0, also γ N(c), are at most its value at w = 0**
  The fields y, y', k are any affine functions of the coordinates w; that the links of the chart are unit quaternions is not used, so w runs over
  more than the chart.  A gap of Q0 is a hypothesis here: for a field k with a free value at
  the root it fails at the commuting holonomies; with the root fixed see ym/LineGap.  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.AffSq
import ym.LinkAbs

namespace BoxAff

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap
open SheetSum (qa qg qo)
open RectStokes (cj)
open CurlMove (m1 cu hh plq)
open PlaqBack (fo cub rd)
open LinkAbs (gt ls)
open GaussSum (sm sm_app)
open AffSq

section
variable {n : Nat}

theorem ah_m1 {f : (Nat → Q) → H4 Q} (h : Ah n f) : Ah n (fun w => m1 ratR (f w)) := ah_ad h (ah_c (qg ratR (qo ratR)))
theorem ah_cj (a : H4 Q) {f : (Nat → Q) → H4 Q} (h : Ah n f) : Ah n (fun w => cj ratR a (f w)) := ah_r (qc ratR a) (ah_l a h)

/-- **the curl with a background** -/
theorem a_fo (x : Nat → H4 Q) (g : Nat → (Nat → Q) → H4 Q) (hg : ∀ l, Ah n (g l)) (p : Nat × Nat × Nat × Nat) : Ah n (fun w => fo ratR x (fun l => g l w) p) :=
  ah_ad (ah_ad (ah_ad (ah_ad (ah_ad (ah_c ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (ah_m1 (ah_cj (x p.1) (hg p.1))))
    (ah_m1 (ah_cj (qm ratR (x p.1) (x p.2.1)) (hg p.2.1)))) (ah_m1 (ah_cj (qm ratR (x p.1) (x p.2.1)) (ah_qc (hg p.2.2.1)))))
    (ah_m1 (ah_cj (qm ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (x p.2.2.1))) (ah_qc (hg p.2.2.2))))) (ah_c (m1 ratR (plq ratR x p)))

/-- **the time plaquette** -/
theorem a_gt (B B' : H4 Q) (k y' k' y : (Nat → Q) → H4 Q) (hk : Ah n k) (hy' : Ah n y') (hk' : Ah n k') (hy : Ah n y) :
    Ah n (fun w => gt ratR (k w) (y' w) (k' w) B' (y w) B) :=
  ah_ad (ah_ad (ah_m1 hy) (ah_ng (ah_ad (ah_ad (ah_ad (ah_c ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (ah_m1 hk)) (ah_m1 hy')) (ah_m1 (ah_cj B' (ah_qc hk'))))))
    (ah_c (qg ratR (m1 ratR (qm ratR B' (qc ratR B)))))
end

/-- a list of functions of a class -/
theorem mm {A F : Type} (C : F → Prop) (f : A → F) (h : ∀ a, C (f a)) : ∀ (L : List A) (g : F), g ∈ L.map f → C g
  | [], _, m => nomatch m
  | a :: L, g, m => by
    cases m with
    | head => exact h a
    | tail _ m => exact mm C f h L g m
theorem ma {F : Type} (C : F → Prop) (l' : List F) (h' : ∀ g, g ∈ l' → C g) : ∀ l : List F, (∀ g, g ∈ l → C g) → ∀ g, g ∈ l ++ l' → C g
  | [], _, g, m => h' g m
  | a :: l, h, g, m => by
    cases m with
    | head => exact h _ (List.Mem.head _)
    | tail _ m => exact ma C l' h' l (fun g hg => h g (List.Mem.tail _ hg)) g m
theorem sm_mp {A F : Type} (f : A → F) (G : F → Q) : ∀ L : List A, sm ratR G (L.map f) = sm ratR (fun a => G (f a)) L
  | [] => rfl
  | a :: L => congrArg (ratR.add (G (f a))) (sm_mp f G L)

section
variable (n : Nat) (s t : Nat → Nat) (B B' : Nat → H4 Q) (y y' k : Nat → (Nat → Q) → H4 Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))

/-- the functions of a slice -/
def Fs : List ((Nat → Q) → H4 Q) :=
  L.map (fun l w => gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l)) ++
    (P.map (fun p w => fo ratR B (fun l => cj ratR (qc ratR (B l)) (y l w)) p) ++ P.map (fun p w => fo ratR B' (fun l => cj ratR (qc ratR (B' l)) (y' l w)) p))

/-- **the form** -/
theorem sq (w : Nat → Q) : sm ratR (fun f => qn ratR (f w)) (Fs s t B B' y y' k L P) =
    ratR.add (sm ratR (fun l => qn ratR (gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l))) L)
      (ratR.add (sm ratR (cub ratR B (rd ratR B (fun l => y l w))) P) (sm ratR (cub ratR B' (rd ratR B' (fun l => y' l w))) P)) := by
  unfold Fs
  rw [sm_app, sm_app, sm_mp, sm_mp, sm_mp]
  rfl

variable (hy : ∀ l, Ah n (y l)) (hy' : ∀ l, Ah n (y' l)) (hk : ∀ i, Ah n (k i))

include hy hy' hk in
theorem ah_fs : ∀ f, f ∈ Fs s t B B' y y' k L P → Ah n f :=
  ma _ _ (ma _ _ (mm _ _ (fun p => a_fo B' _ (fun l => ah_cj _ (hy' l)) p) P) _ (mm _ _ (fun p => a_fo B _ (fun l => ah_cj _ (hy l)) p) P)) _
    (mm _ _ (fun l => a_gt (B l) (B' l) _ _ _ _ (hk _) (hy' l) (hk _) (hy l)) L)

include hy hy' hk in
/-- **the centre of the form of a slice** -/
theorem box (γ : Q) (N : (Nat → Q) → Q) (hg : ∀ w, ratO.le (ratR.mul γ (N w)) (Q0 (Fs s t B B' y y' k L P) w)) :
    ∃ (c : Nat → Q) (r : Q), ratO.le ratR.zero r ∧ ratO.le r (sm ratR (fun f => qn ratR (f z0)) (Fs s t B B' y y' k L P)) ∧
      ratO.le (ratR.mul γ (N c)) (sm ratR (fun f => qn ratR (f z0)) (Fs s t B B' y y' k L P)) ∧
      ∀ w, ratR.add (sm ratR (fun l => qn ratR (gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l))) L)
        (ratR.add (sm ratR (cub ratR B (rd ratR B (fun l => y l w))) P) (sm ratR (cub ratR B' (rd ratR B' (fun l => y' l w))) P)) =
        ratR.add (Q0 (Fs s t B B' y y' k L P) (ln w ratR.one c)) r := by
  obtain ⟨c, r, r0, r1, g, e⟩ := gap n (Fs s t B B' y y' k L P) (ah_fs n s t B B' y y' k L P hy hy' hk) γ N hg
  exact ⟨c, r, r0, r1, g, fun w => (sq s t B B' y y' k L P w).symm.trans (e w)⟩
end

end BoxAff
#print axioms BoxAff.ah_m1
#print axioms BoxAff.ah_cj
#print axioms BoxAff.a_fo
#print axioms BoxAff.a_gt
#print axioms BoxAff.mm
#print axioms BoxAff.ma
#print axioms BoxAff.sm_mp
#print axioms BoxAff.sq
#print axioms BoxAff.ah_fs
#print axioms BoxAff.box
