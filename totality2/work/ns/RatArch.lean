/-
  ns/RatArch.lean — T37 cycle 1870 (goal G860c2): ℚ is Archimedean, so halving rates over ℚ are Cauchy.
    cast_q        n·1 = n/1 in lib/Rat (normal form)
    rat_arch      every x ∈ ℚ satisfies x ≤ |num x|·1   (ratOrd of ns/RatModel)
    rat_cauchy    (s_{j+J} − s_j)² ≤ D·hʲ over ℚ with 2h = 1  ⇒  s is a Cauchy sequence (lib/CauchySeq)
  With RealArch this closes the Archimedean hypothesis of RealBridge for rational schemes.
  Lean 4 core plus ns/RealArch, ns/RatModel, lib/CReal.
-/
import ns.RealArch
import lib.CReal

namespace RatArch
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch LibRat LibInt RatModel

theorem one_pos' : 0 < 1 := Nat.succ_le_succ (Nat.zero_le 0)

theorem cast_q : ∀ k : Nat, castN ratR k = normQ (Int.ofNat k) 1 one_pos'
  | 0 => rfl
  | k + 1 => by
    show addQ oneQ (castN ratR k) = normQ (Int.ofNat (k + 1)) 1 one_pos'
    rw [cast_q k]
    show addQ (normQ 1 1 one_pos') (normQ (Int.ofNat k) 1 one_pos') = normQ (Int.ofNat (k + 1)) 1 one_pos'
    rw [add_nn]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    have e1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    have e2 : Int.ofNat (1 * 1) = 1 := rfl
    rw [e1, e2]
    lib_int

theorem nn_of (n : Nat) (num : Int) (den : Nat) (hd : 0 < den) (hn : n = absN num) :
    ∃ k, Int.ofNat n * Int.ofNat den + -num * Int.ofNat 1 = Int.ofNat k := by
  cases den with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ e =>
    cases num with
    | ofNat a =>
      rw [hn]
      refine ⟨a * e, ?_⟩
      show Int.ofNat a * Int.ofNat (e + 1) + -(Int.ofNat a) * Int.ofNat 1 = Int.ofNat a * Int.ofNat e
      have e1 : Int.ofNat (e + 1) = Int.ofNat e + 1 := rfl
      rw [e1]; lib_int
    | negSucc a =>
      rw [hn]
      refine ⟨(a + 1) * (e + 1) + (a + 1), ?_⟩
      show Int.ofNat (a + 1) * Int.ofNat (e + 1) + -(Int.negSucc a) * Int.ofNat 1
        = Int.ofNat (a + 1) * Int.ofNat (e + 1) + Int.ofNat (a + 1)
      have e1 : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
      rw [e1]; lib_int

theorem rat_arch (x : Q) : ∃ n, Le ratR ratOrd.toCone x (castN ratR n) := by
  refine ⟨absN x.num, ratR.add (castN ratR (absN x.num)) (ratR.neg x), ?_, by lib_ring⟩
  show NN (addQ (castN ratR (absN x.num)) (negQ x))
  have hx : negQ x = negQ (normQ x.num x.den x.den_pos) := congrArg negQ (self_norm x)
  rw [cast_q, hx, neg_n, add_nn]
  exact nn_normQ _ (nn_of (absN x.num) x.num x.den x.den_pos rfl)

theorem rat_cauchy (D hh : Q) (hhn : ratOrd.nn hh) (hh2 : ratR.mul hh (tw ratR) = ratR.one) (s : Nat → Q)
    (hb : ∀ j J, Le ratR ratOrd.toCone (ratR.mul (sub ratR (s (j + J)) (s j)) (sub ratR (s (j + J)) (s j)))
      (ratR.mul D (EnstGronwall.pwr ratR hh j))) :
    Cauchy ratR (posO ratR ratOrd) s :=
  cauchy_half ratR ratOrd invQ mul_invQ LibRat.one_ne_zero rat_arch D hh hhn hh2 s hb

end RatArch

#print axioms RatArch.cast_q
#print axioms RatArch.nn_of
#print axioms RatArch.rat_arch
#print axioms RatArch.rat_cauchy
