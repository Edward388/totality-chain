/-
  ym/LocUniq — T45C-g5 step g5-9f: the infinite-volume expectations do not depend on the box from which the sequence of
  boxes starts.  Two limits of the same sequence of box expectations are equal as real numbers (they differ by at most
  e from some index on, for every e > 0), so for a family of observables the sequences ym/BoxConv.Slim started at h₀
  and at h₀′ ≥ h₀ define the same real number.  In particular the translation invariance ⟨S^a F⟩ = ⟨F⟩ and the
  reflection invariance ⟨θ S^a F⟩ = ⟨F⟩ hold in infinite volume.
    lim_uniq      two limits of one sequence of boxes are equal
    fam_up        a family from h₀ on is a family from h₀′ on
    slim_indep    **independence of the starting box**
    slim_shift, slim_mir   **translation and reflection invariance in infinite volume**
  Lean 4 core only, no axioms.
-/
import ym.LocVac

namespace LocUniq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP
  BoxLim BoxComp BoxConv LinkShift LinkMask LocFam LocInf LocVac GapInf

theorem lim_uniq (A : Nat → RS) (S T : RS) (hS : Conv A S) (hT : Conv A T) :
    ∀ e, qpos e → ∃ N0, ∀ N, N0 ≤ N → qclose e (S N) (T N) := fun e he => by
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  generalize LibCauchy.half ratR ratPos ratOF e = d at hd ed
  obtain ⟨K1, h1⟩ := hS d hd
  obtain ⟨K2, h2⟩ := hT d hd
  obtain ⟨N1, g1⟩ := h1 (K1 + K2) (Nat.le_add_right _ _)
  obtain ⟨N2, g2⟩ := h2 (K1 + K2) (Nat.le_add_left _ _)
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have t := LibCauchy.close_tri ratR ratPos (LibCauchy.close_symm ratR ratPos (g1 N (Nat.le_trans (Nat.le_add_right _ _) hN)))
    (g2 N (Nat.le_trans (Nat.le_add_left _ _) hN))
  rw [ed] at t
  exact t

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem fam_up {Ds h0 h1 mo : Nat} (hle : h0 ≤ h1) (p : Nat → List Nat) (X : Nat → MP) (f : Fam G h hh Ds h0 mo p X) :
    Fam G h hh Ds h1 mo p X :=
  ⟨fun H hH => f.ob H (Nat.le_trans hle hH), fun H hH => f.vars H (Nat.le_trans hle hH),
    fun H d hH => f.same H d (Nat.le_trans hle hH)⟩

include hh in
/-- **the infinite-volume expectation does not depend on the starting box** -/
theorem slim_indep (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    {Ds : Nat} (h0 h1 mo : Nat) (h00 : 0 < h0) (hle : h0 ≤ h1) (p : Nat → List Nat) (X : Nat → MP)
    (f : Fam G h hh Ds h0 mo p X) (e : Q) (he : qpos e) :
    ∃ N0, ∀ N, N0 ≤ N → qclose e (Slim G h hh β h0 X N) (Slim G h hh β h1 X N) :=
  lim_uniq _ _ _ (conv_fam G h hh hN β mf κf ms κs u x y sm h0 mo h00 p X f).1
    (conv_fam G h hh hN β mf κf ms κs u x y sm h1 mo (Nat.lt_of_lt_of_le h00 hle) p X (fam_up G h hh hle p X f)).1 e he

include hh in
/-- **translation invariance in infinite volume** -/
theorem slim_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q)
    (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y) (F0 : Nat → MP) (n n0 h0 D a : Nat) (h00 : 0 < h0)
    (S S0 : Nat → List (Site × (Dir × Dir))) (pc : Pc G h hh n h0 D S (lo G F0 a)) (pc0 : Pc G h hh n0 h0 D S0 (lo G F0 0))
    (e : Q) (he : qpos e) : ∃ N0, ∀ N, N0 ≤ N → qclose e (Slim G h hh β h0 (lo G F0 a) N) (Slim G h hh β h0 (lo G F0 0) N) :=
  lim_uniq _ _ _
    (conv_ext _ _ _ 0 (fun K _ N => lat_lo G h hh hgrp hOX β F0 a K N)
      (conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n h0 D S _ pc)).1)
    (conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n0 h0 D S0 _ pc0)).1 e he

include hh in
/-- **reflection invariance in infinite volume** -/
theorem slim_mir (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N) (β : Q)
    (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y) (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP)
    (lc : Loc G h hh w m Lk F0) (n n0 h0 D a : Nat) (h00 : 0 < h0) (S S0 : Nat → List (Site × (Dir × Dir)))
    (pc : Pc G h hh n h0 D S (mir G F0 a)) (pc0 : Pc G h hh n0 h0 D S0 (lo G F0 0)) (e : Q) (he : qpos e) :
    ∃ N0, ∀ N, N0 ≤ N → qclose e (Slim G h hh β h0 (mir G F0 a) N) (Slim G h hh β h0 (lo G F0 0) N) :=
  lim_uniq _ _ _
    (conv_ext _ _ _ (w + (m + a)) (fun K hK N => lat_mir G h hh hgrp hOX hB β w m Lk F0 lc a K N
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hK) (Nat.le_succ K)) (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hK)))
      (conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n h0 D S _ pc)).1)
    (conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n0 h0 D S0 _ pc0)).1 e he

end

end LocUniq

#print axioms LocUniq.lim_uniq
#print axioms LocUniq.slim_indep
#print axioms LocUniq.slim_shift
#print axioms LocUniq.slim_mir
