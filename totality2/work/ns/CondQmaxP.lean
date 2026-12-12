/-
  ns/CondQmaxP.lean — T37 (goal G859c2-s6h): a cutoff-uniform bound on Q = νZ + hν²A at every time from the
  time-integrated budget, for the Galerkin scheme with a projected force, over an ordered field — the window-start
  hypothesis of ns/GlobalCondQP. With K₀(s) = 4ν³Z_s + 2hν⁴A_s, b_t = 2hC·Z_t², single steps 4b_t ≤ 4ν³:
    inside_K0     piece [s, s + n) with budget, m ≤ n  ⇒  K₀(s + m) ≤ 2·K₀(s)         (PieceEnstP on [s, s + m))
    all_K0        K₀(T) ≤ 2^(J+1)·K₀(0) at the current piece J of T (GreedyCut.greedy)
    pw_le         1 ≤ x, a ≤ b  ⇒  x^a ≤ x^b
    q_le_K0       2ν²·Q(T) ≤ K₀(T)
    cond_QmaxP    Σ_{t<T} b_t ≤ B for all T and not (Jm + 1)·4ν³ ≤ 4B  ⇒  2ν²·Q(T) ≤ 2^(Jm+1)·K₀(0) for all T.
  Lean 4 core plus ns/CondGlobalP, ns/RatModel.
-/
import ns.CondGlobalP

namespace CondQmaxP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount CondEnstP EnstGronwall
  PieceEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem pw_le (x : R) (hx : Le K O.toCone K.one x) (a b : Nat) (hab : a ≤ b) :
    Le K O.toCone (pwr K x a) (pwr K x b) := by
  have hx0 : O.nn x := by
    obtain ⟨e, he, E⟩ := hx
    rw [← E]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) he
  induction hab with
  | refl => exact le_refl' K O.toCone _
  | @step k _ ih =>
    refine le_trans' K O.toCone _ _ _ ih ?_
    have m := le_mul_nn K O.toCone (pwr K x k) K.one x (pwr_nn K O x hx0 k) hx
    refine le_trans' K O.toCone _ _ _ (SumGronwall.le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ m (SumGronwall.le_eq K O _ _ ?_))
    · lib_ring
    · show _ = K.mul x (pwr K x k); lib_ring

include mul_inv h10 in
/-- **Inside a piece**: K₀(s + m) ≤ 2·K₀(s) for m ≤ n. -/
theorem inside_K0 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (s n : Nat)
    (hB : Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n)
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n))
      (cE K ν)) (m : Nat) (hm : m ≤ n) :
    Le K O.toCone (K0E K ν h (TriSum.Zf K l (wt K kz) u (s + m)) (TriSum.Af K l (wt K kz) u (s + m)))
      (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) u s) (TriSum.Af K l (wt K kz) u s))
        (K0E K ν h (TriSum.Zf K l (wt K kz) u s) (TriSum.Af K l (wt K kz) u s))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : O.nn (TriSum.Zf K l (wt K kz) u s) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  have hA : O.nn (TriSum.Af K l (wt K kz) u s) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm' : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hK : O.nn (K0E K ν h (TriSum.Zf K l (wt K kz) u s) (TriSum.Af K l (wt K kz) u s)) :=
    O.nn_add _ _ (O.nn_mul _ _ hm' (O.nn_mul _ _ hν hZ))
      (O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) hA))
  cases m with
  | zero => exact ⟨_, hK, rfl⟩
  | succ k =>
    have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t))) t) := fun t =>
      O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
    have mo := PieceAllP.sum_mono K O _ hb (k + 1) n hm
    have hBm := le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ mo mo) hB
    exact piece_enstP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 s (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)) hBm

include mul_inv h10 in
/-- **Every time**: K₀(T) ≤ 2^(J+1)·K₀(0) at the current greedy piece J of T. -/
theorem all_K0 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (T J : Nat) (len : Nat → Nat)
    (hI : GreedyCut.Inv K O (cE K ν) (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) T J len) :
    Le K O.toCone (K0E K ν h (TriSum.Zf K l (wt K kz) u T) (TriSum.Af K l (wt K kz) u T))
      (K.mul (pwr K (K.add K.one K.one) (J + 1))
        (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  obtain ⟨hA, hB, _, _, hE1, hE2⟩ := hI
  obtain ⟨k, e⟩ := CondGlobalP.le_ex hE1
  have hlt : cut len J + k < cut len J + len J := by
    have t := hE2
    rw [e] at t
    exact t
  have hk : k ≤ len J := Nat.le_of_lt (CondGlobalP.lt_cancel (cut len J) k (len J) hlt)
  have hB' : ∀ j, Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j))
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j)))
      (cE K ν) := fun j => hB j
  have ins := inside_K0 K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 (cut len J) (len J) (hB' J) k hk
  have ch := piece_chainP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 len hA hB' J
  have ch2 := le_add' K O.toCone _ _ _ _ ch ch
  rw [e]
  refine le_trans' K O.toCone _ _ _ ins (le_trans' K O.toCone _ _ _ ch2 (SumGronwall.le_eq K O _ _ ?_))
  show _ = K.mul (K.mul (K.add K.one K.one) (pwr K (K.add K.one K.one) J)) _
  generalize pwr K (K.add K.one K.one) J = P
  generalize K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0) = X
  lib_ring

/-- **2ν²·Q ≤ K₀**. -/
theorem q_le_K0 (ν h Z A : R) (hν : O.nn ν) (hZ : O.nn Z) :
    Le K O.toCone (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A)))
      (K0E K ν h Z A) :=
  ⟨K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν Z),
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) (O.nn_mul _ _ hν hZ), by
      show _ = K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Z))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) A))
      lib_ring⟩

include mul_inv h10 in
/-- **Cutoff-uniform bound on Q at every time** from the budget Σ_{t<T} b_t ≤ B (all T). -/
theorem cond_QmaxP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero)
    (hsmall : ∀ t, Le K O.toCone (GreedyCut.q4 K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) t)) (cE K ν))
    (B : R) (hBT : ∀ T, Le K O.toCone (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) T) B)
    (Jm : Nat) (hJm : ¬ Le K O.toCone (K.mul (castN K (Jm + 1)) (cE K ν)) (GreedyCut.q4 K B)) (T : Nat) :
    Le K O.toCone (K.mul (K.add (K.mul ν ν) (K.mul ν ν))
        (EnstGlobal.Q K ν h (Zs K l kz u) (As K l kz u) T))
      (K.mul (pwr K (K.add K.one K.one) (Jm + 1))
        (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (TriSum.Zf K l (wt K kz) u t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u t r))) l
  have hA : ∀ t, O.nn (TriSum.Af K l (wt K kz) u t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u t r))) l
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm' : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hc : O.nn (cE K ν) := O.nn_mul _ _ hm' hν
  have hK : O.nn (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0)) :=
    O.nn_add _ _ (O.nn_mul _ _ hm' (O.nn_mul _ _ hν (hZ 0)))
      (O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) (hA 0)))
  have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) t) := fun t =>
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
  obtain ⟨J, len, hI⟩ := GreedyCut.greedy K O (cE K ν) _ hb hsmall T
  have cnt := GreedyCut.count_T K O (cE K ν) _ hb T J len hI
  have a := all_K0 K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 T J len hI
  -- J ≤ Jm
  have hJ : J ≤ Jm := by
    cases Nat.lt_or_ge Jm J with
    | inr g => exact g
    | inl l2 =>
      exfalso
      apply hJm
      have c1 := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone (Jm + 1) J l2) hc
      have bB := hBT T
      have b4 := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ bB bB) (le_add' K O.toCone _ _ _ _ bB bB)
      exact le_trans' K O.toCone _ _ _ c1 (le_trans' K O.toCone _ _ _ cnt b4)
  have two : Le K O.toCone K.one (K.add K.one K.one) := ⟨K.one, RatModel.nn_one' K O.toCone, rfl⟩
  have pw := pw_le K O (K.add K.one K.one) two (J + 1) (Jm + 1) (Nat.succ_le_succ hJ)
  have pw2 := ForceSob.le_mul_right' K O.toCone pw hK
  exact le_trans' K O.toCone _ _ _ (q_le_K0 K O ν h _ _ hν (hZ T)) (le_trans' K O.toCone _ _ _ a pw2)

end Gen
end CondQmaxP

#print axioms CondQmaxP.pw_le
#print axioms CondQmaxP.inside_K0
#print axioms CondQmaxP.all_K0
#print axioms CondQmaxP.q_le_K0
#print axioms CondQmaxP.cond_QmaxP
