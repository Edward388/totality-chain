/-
  T330 piece 2603. found/Pnp2603 -- H67 path (i), piece K3e: the majority half of OPS 2018 Lemma 23 for NAND circuits.
  OPS 2018 Lemma 23 (hm.pdf, original checked) turns many circuits that are each right on most of a point set into
  one circuit that is right everywhere, by majority. Here: R is a list of well-formed NAND circuits (with output wires)
  of size at most s on n + 1 inputs; at every point y, D times the number of circuits in R wrong at y is at most |R|;
  |pts| 2^k < D^(h+1) and k + 1 = 2 (h + 1). Then some well-formed NAND circuit of size at most 3 + k s + 3 (h+1) k
  computes f on every point of pts (lemma23). Proof: Pnp2594.maj_exists picks k voters, Pnp2600.vote_thr joins them,
  Pnp2601 gives well-formedness and the output wire bound.
    * GoodR, goodV_of, sumC_le, lemma23.
  CIC dependence: none.
-/
import found.Pnp2601
namespace Found.Pnp2603
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2591 (wcnt)
open Found.Pnp2600 (GoodV votes voteC voteO nthD sumC vote_thr len_voteC)
open Found.Pnp2601 (wf_voteC out_lt)

def GoodR (n s : Nat) (V : Prod (List NG) Nat) : Prop := WFC n 0 V.1 /\ V.2 < n + V.1.length /\ V.1.length ≤ s

theorem goodV_of (n s : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR n s V) :
    forall T : List (Prod (List NG) Nat), (forall V, List.Mem V T -> List.Mem V R) -> GoodV n T
  | [], _ => trivial
  | V :: T, hT => by
    have g := hR V (hT V (List.Mem.head _))
    exact ⟨⟨g.1, g.2.1⟩, goodV_of n s R hR T (fun W hW => hT W (List.Mem.tail _ hW))⟩

theorem sumC_le (n s : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR n s V) :
    forall T : List (Prod (List NG) Nat), (forall V, List.Mem V T -> List.Mem V R) -> sumC T ≤ T.length * s
  | [], _ => Nat.zero_le _
  | V :: T, hT => by
    have g := hR V (hT V (List.Mem.head _))
    show V.1.length + sumC T ≤ (T.length + 1) * s
    have e : (T.length + 1) * s = s + T.length * s := by lib_nat
    rw [e]
    exact Nat.add_le_add g.2.2 (sumC_le n s R hR T (fun W hW => hT W (List.Mem.tail _ hW)))

/-- **OPS Lemma 23, majority half: one small NAND circuit computes f on all points.** -/
theorem lemma23 (n s k h D : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (hr : 1 ≤ R.length) (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hD : forall y, D * wcnt (fun V => xor (votes y V) (f y)) R ≤ R.length)
    (hN : pts.length * 2 ^ k < D ^ (h + 1)) :
    Exists fun C : List NG => Exists fun o : Nat => WFC (n + 1) 0 C /\ o < n + 1 + C.length /\
      C.length ≤ 3 + k * s + 3 * (h + 1) * k /\ forall y, List.Mem y pts -> rdW (runN y C) o = f y := by
  obtain ⟨T, hl, hT, hv⟩ := Found.Pnp2594.maj_exists (fun V y => votes y V) f R pts k (h + 1) D hr hkh hD hN
  have hg := goodV_of (n + 1) s R hR T hT
  refine ⟨voteC (n + 1) (h + 1) T, nthD (voteO (n + 1) (h + 1) T) h, wf_voteC n (h + 1) T hg, out_lt n h T, ?_, ?_⟩
  · rw [len_voteC, hl]
    have b := sumC_le (n + 1) s R hR T hT
    rw [hl] at b
    exact Nat.add_le_add_right (Nat.add_le_add_left b 3) _
  · intro y hy
    rw [vote_thr y n h (hpts y hy) T hg]
    exact hv y hy

end Found.Pnp2603

#print axioms Found.Pnp2603.goodV_of
#print axioms Found.Pnp2603.sumC_le
#print axioms Found.Pnp2603.lemma23
