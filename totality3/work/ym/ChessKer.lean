/-
  ym/ChessKer — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14b): the chessboard inequality of ym/ChessWord for symmetric kernels on configurations of SU(2).
  V is the kernel of a slab and D the kernel of a slab with an insertion, both symmetric; the word of slabs is the composition of the kernels under the Haar integral.
    kw_ap    the kernel of a composed word is the composition
    mir      the kernel of the reflected word is the transposed kernel
    cy, rfl' **the traces of the words are cyclic and satisfy the inequality of Cauchy and Schwarz with the reflection**
    chess    **tr(D V^(n−1))^n tr(V^n) ≤ tr(D^n) tr(V^n)^n for n = 2^k**, if the traces are not negative and tr(V^n) > 0
  No kernel of the Wilson action is inserted here; an insertion at one plaquette of a slab must be made symmetric first.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessWord
import ym.StepPair

namespace ChessKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open OpPow (evm)
open ChessWord (Cy Rf F rf rm p2 ap_n)
open YMChain (Pos)

section
variable (S : Nat)

/-- B is the transpose of A -/
def Tp (A B : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → evC SU2.N A (cat [x, y]) = evC SU2.N B (cat [y, x])

theorem tp_cmp (A A' B B' : MP) (hA : Tp S A A') (hB : Tp S B B') : Tp S (cmp S A B) (cmp S B' A') := fun x y hx hy ux uy =>
  iL_ext S _ _ _ _ (fun z hz uz => by
    rw [cmp_in S A B z x y hz hx hy, cmp_in S B' A' z y x hz hy hx, hA x z hx hz ux uz, hB z y hz hy uz uy]
    exact ratR.mul_comm _ _)

theorem pk2 (A : MP) (z x : Cf) (hz : z.length = S) (hx : x.length = S) : evC SU2.N (pk S 2 1 0 A) (cat [z, x]) = evC SU2.N A (cat [x, z]) :=
  pk_val S [z, x] 1 0 A (bk_cons hz (bk_cons hx (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hx hz

theorem sq_l (A A' : MP) (h : Tp S A A') : tr S (cmp S A A') = integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 0 A) (pk S 2 1 0 A)) := by
  rw [StepPair.tr_two]
  refine int_eq (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨z, x, e, hz, hx, uz, ux⟩ := split S S c hc uc
  rw [e, OpPow.ecat z x, evm, evm, pk2 S A z x hz hx, h x z hx hz ux uz]

theorem sq_r (B B' : MP) (h : Tp S B B') : tr S (cmp S B B') = integN SU2 haarSU2 (S + S) (mpMul B B) := by
  rw [StepPair.tr_cyc, StepPair.tr_two]
  refine int_eq (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨z, x, e, hz, hx, uz, ux⟩ := split S S c hc uc
  rw [e, OpPow.ecat z x, evm, evm, pk2 S B' z x hz hx, ← h z x hz hx uz ux]

/-- **Cauchy and Schwarz for traces** -/
theorem cs_tr (A A' B B' : MP) (hA : Tp S A A') (hB : Tp S B B') : ratO.le (ratR.mul (tr S (cmp S A B)) (tr S (cmp S A B))) (ratR.mul (tr S (cmp S A A')) (tr S (cmp S B B'))) := by
  rw [sq_l S A A' hA, sq_r S B B' hB, StepPair.tr_two]
  exact IntCS.int_cs (S + S) _ _

variable (K : Bool → MP) (hK : ∀ a, Sy S (K a))

/-- the kernel of a word a u -/
def kw (a : Bool) : List Bool → MP
  | [] => K a
  | b :: u => cmp S (K a) (kw b u)

theorem kw_ap (b : Bool) (v : List Bool) : ∀ (u : List Bool) (a : Bool), VE S (kw S K a (u ++ b :: v)) (cmp S (kw S K a u) (kw S K b v))
  | [], _ => ve_refl S _
  | c :: u, a => fun x y hx hy ux uy =>
    (cmp_ext S (K a) (K a) _ _ (ve_refl S _) (kw_ap b v u c) x y hx hy ux uy).trans (assoc S (K a) (kw S K c u) (kw S K b v) x y hx hy ux uy).symm

include hK in
/-- **the reflected word** -/
theorem mir : ∀ (u : List Bool) (a : Bool), ∃ c z, rf (a :: u) = c :: z ∧ Tp S (kw S K a u) (kw S K c z)
  | [], a => ⟨a, [], rfl, hK a⟩
  | b :: u, a => by
    obtain ⟨c, z, e, h⟩ := mir u b
    refine ⟨c, z ++ [a], ?_, ?_⟩
    · show rf (b :: u) ++ [a] = _
      rw [e]
      rfl
    · intro x y hx hy ux uy
      have t := tp_cmp S (K a) (K a) (kw S K b u) (kw S K c z) (hK a) h x y hx hy ux uy
      exact t.trans (kw_ap S K a [] z c y x hy hx uy ux).symm

/-- the trace of a word; the empty word has no trace and gets the value 1 -/
def val : List Bool → Q
  | [] => ratR.one
  | a :: u => tr S (kw S K a u)

theorem cy : Cy (val S K) := fun u v => by
  cases u with
  | nil => rw [ap_n]; rfl
  | cons a u =>
    cases v with
    | nil => rw [ap_n]; rfl
    | cons b v =>
      show tr S (kw S K a (u ++ b :: v)) = tr S (kw S K b (v ++ a :: u))
      rw [tr_ext S _ _ (kw_ap S K b v u a), tr_ext S _ _ (kw_ap S K a u v b), StepPair.tr_cyc]

include hK in
theorem rfl' : Rf (val S K) := fun u v hu hv => by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b v =>
      obtain ⟨c, z, e, h⟩ := mir S K hK u a
      obtain ⟨d, y, e', h'⟩ := mir S K hK v b
      rw [e, e']
      show ratO.le (ratR.mul (tr S (kw S K a (u ++ b :: v))) (tr S (kw S K a (u ++ b :: v)))) (ratR.mul (tr S (kw S K a (u ++ c :: z))) (tr S (kw S K b (v ++ d :: y))))
      rw [tr_ext S _ _ (kw_ap S K b v u a), tr_ext S _ _ (kw_ap S K c z u a), tr_ext S _ _ (kw_ap S K d y v b)]
      exact cs_tr S _ _ _ _ h h'

include hK in
/-- **the chessboard inequality for a slab with an insertion** -/
theorem chess (v0 : ∀ w, ratO.le ratR.zero (val S K w)) (k : Nat) (z0 : Pos ratR ratO (F (val S K) 0 (p2 k))) :
    ratO.le (ratR.mul (ChessWord.sq (F (val S K) 1 (rm 0 k)) k) (F (val S K) 0 (p2 k))) (ratR.mul (F (val S K) (p2 k) 0) (ChessWord.sq (F (val S K) 0 (p2 k)) k)) :=
  ChessWord.chess (val S K) (cy S K) (rfl' S K hK) v0 k z0
end

end ChessKer
#print axioms ChessKer.tp_cmp
#print axioms ChessKer.pk2
#print axioms ChessKer.sq_l
#print axioms ChessKer.sq_r
#print axioms ChessKer.cs_tr
#print axioms ChessKer.kw_ap
#print axioms ChessKer.mir
#print axioms ChessKer.cy
#print axioms ChessKer.rfl'
#print axioms ChessKer.chess
