/-
  ym/RenKer — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 3): the trace of the powers of a kernel does not
  depend on the numbering of the links.
    rn        a configuration with its links renumbered from the coding B to the coding A of ym/Recode
    ren_int   the integral over the links does not see the renumbering
    ren_kp    if V at (x, y) is V' at the renumbered (x, y), then the same holds for the kernels of n + 1 steps
    ren_tr    **and their traces are equal**
  Used to compare the kernel of the box in the numbering of ym/BoxKer with the one in the numbering of ym/SliceTree.
  Lean 4 core only, no axioms.
-/
import ym.Recode

namespace RenKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer Recode

section
variable {K : Type} {W : K → Prop} {n : Nat} (A B : Cod K W n)

/-- the renumbered configuration -/
def rn (c : Cf) : Cf := tb (fun d => gt c (tr2 A B d)) 0 n

theorem rn_len (c : Cf) : (rn A B c).length = n := tb_len _ n 0

theorem rn_uc (c : Cf) (hc : c.length = n) (uc : UC c) : UC (rn A B c) := tb_uc _ n 0 (fun d hd => by
  rw [Nat.zero_add]
  exact gt_un c _ (by rw [hc]; exact tr2_in A B d hd) uc)

theorem rn_at (c : Cf) (hc : c.length = n) (d : Nat) : gt c (tr2 A B d) = gt (rn A B c) d := by
  cases Nat.lt_or_ge d n with
  | inl g =>
    unfold rn
    rw [tb_gt _ n 0 d g, Nat.zero_add]
  | inr g =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex g
    have o1 := gt_out c f
    have o2 := gt_out (rn A B c) f
    rw [hc, ← ef] at o1
    rw [rn_len, ← ef] at o2
    rw [tr2_ge A B d g, o1, o2]

/-- **the values of the links** -/
theorem rn_gt (c : Cf) (hc : c.length = n) (k : K) (hk : W k) : gt (rn A B c) (A.enc k) = gt c (B.enc k) := by
  rw [← rn_at A B c hc, tr2_lt A B _ (A.lt k hk), A.de k hk]

/-- **the integral** -/
theorem ren_int (F H : MP) (h : ∀ c : Cf, c.length = n → UC c → evC SU2.N F c = evC SU2.N H (rn A B c)) : integN SU2 haarSU2 n F = integN SU2 haarSU2 n H :=
  (int_eq n F (renP (TransLink.renV 8 (tr2 A B)) H) (fun c hc uc => (h c hc uc).trans (ev_ren (tr2 A B) H c _ (rn_at A B c hc)).symm)).trans
    (integN_ren SU2 haarSU2 n (Nat.succ_pos 7) (tr2 A B) (tr2 B A) (TransLink.renV 8 (tr2 A B)) (tr2_perm A B) (TransLink.isRen 8 (tr2 A B)) H)

theorem ren_iL (F H : MP) (c c' : Cf) (h : ∀ u : Cf, u.length = n → UC u → evC SU2.N F (u ++ c) = evC SU2.N H (rn A B u ++ c')) :
    evC SU2.N (iL n F) c = evC SU2.N (iL n H) c' := by
  rw [iL_fz, iL_fz]
  refine ren_int A B _ _ (fun u hu uu => ?_)
  rw [fz_val n c u F hu, fz_val n c' _ H (rn_len A B u)]
  exact h u hu uu

/-- V at (x, y) is V' at the renumbered (x, y) -/
def Rn (V V' : MP) : Prop := ∀ x y : Cf, x.length = n → y.length = n → UC x → UC y → evC SU2.N V (cat [x, y]) = evC SU2.N V' (cat [rn A B x, rn A B y])

theorem ren_cmp (V V' U U' : MP) (h : Rn A B V V') (h' : Rn A B U U') : Rn A B (cmp n V U) (cmp n V' U') := fun x y hx hy ux uy =>
  ren_iL A B _ _ _ _ (fun z hz uz => by
    rw [cmp_in n V U z x y hz hx hy, cmp_in n V' U' _ _ _ (rn_len A B z) (rn_len A B x) (rn_len A B y), h x z hx hz ux uz, h' z y hz hy uz uy])

/-- **the kernels of n + 1 steps** -/
theorem ren_kp (V V' : MP) (h : Rn A B V V') : ∀ j, Rn A B (kp n V j) (kp n V' j)
  | 0 => h
  | j + 1 => ren_cmp A B _ _ _ _ h (ren_kp V V' h j)

theorem dia (S : Nat) (V : MP) (x : Cf) (hx : x.length = S) : evC SU2.N (pk S 1 0 0 V) x = evC SU2.N V (cat [x, x]) := by
  have e := pk_val S [x] 0 0 V (bk_cons hx (bk_nil S)) (show 0 < 1 by decide) (show 0 < 1 by decide) hx hx
  have q : cat [x] = x := apnil x
  rw [q] at e
  exact e

theorem ren_dia (V V' : MP) (h : Rn A B V V') : tr n V = tr n V' :=
  ren_int A B _ _ (fun x hx ux => by
    rw [dia n V x hx, dia n V' _ (rn_len A B x)]
    exact h x x hx hx ux ux)

/-- **the traces of the powers** -/
theorem ren_tr (V V' : MP) (h : Rn A B V V') (j : Nat) : tr n (kp n V j) = tr n (kp n V' j) := ren_dia A B _ _ (ren_kp A B V V' h j)
end

end RenKer

#print axioms RenKer.rn_gt
#print axioms RenKer.ren_int
#print axioms RenKer.ren_kp
#print axioms RenKer.ren_tr
