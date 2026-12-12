/-
  ns/PieceEnstP.lean — T37 (goal G859c2-s6e, piece b): restarting the conditional enstrophy bound on consecutive
  time pieces, for the Galerkin scheme with a projected force (ns/CondEnstP), uniform in the truncation, over an
  ordered field. With K₀(s) = 4ν³Z_s + 2hν⁴A_s (CondEnstP.K0E) and b_t = 2hC·Z_t² (CondEnstP.bE):
    piece_enstP   n ≥ 1, 2·Σ_{s≤t<s+n} b_t ≤ 4ν³  ⇒  K₀(s + n) ≤ 2·K₀(s)
                  (TriProj.tri_zP on the shifted run u(s + ·): the end-time palinstrophy term 2hν⁴A_{s+n} is one
                  term of the dissipation sum, bounded with the rest by SumGronwallR.half_R)
    piece_chainP  cut times σ_0 = 0, σ_{j+1} = σ_j + n_j (n_j ≥ 1), budget ≤ 4ν³/2 on every piece
                  ⇒  K₀(σ_j) ≤ 2^j·K₀(0)
    piece_ZP      ⇒  4ν³·Z_{σ_j} ≤ 2^j·K₀(0)
  A time-integrated budget B = Σ_t 2hC·Z_t² splits into about 4B/(4ν³) + 1 pieces, so Z stays below
  2^(B/ν³ + 1)·K₀(0)/(4ν³): the discrete form of Z(T) ≤ Z(0)·exp(C∫Z²/ν³), without exponentials.

  Lean 4 core plus ns/CondEnstP, ns/SumGronwallR.
-/
import ns.CondEnstP
import ns.SumGronwallR

namespace PieceEnstP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount CondEnstP EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **One piece**: K₀(s + n) ≤ 2·K₀(s) under the budget 2·Σ_{t<n} b_{s+t} ≤ 4ν³. -/
theorem piece_enstP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (s n : Nat) (hn : 1 ≤ n)
    (hB : Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n)
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n))
      (cE K ν)) :
    Le K O.toCone (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) n)
        (TriSum.Af K l (wt K kz) (fun t => u (s + t)) n))
      (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))
        (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u (s + t) r))) l
  have hA : ∀ t, O.nn (TriSum.Af K l (wt K kz) (fun t => u (s + t)) t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u (s + t) r))) l
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hc : O.nn (cE K ν) := O.nn_mul _ _ hm hν
  have hK : O.nn (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0)) :=
    O.nn_add _ _ (O.nn_mul _ _ hm (O.nn_mul _ _ hν (hZ 0)))
      (O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) (hA 0)))
  have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t))) t) := fun t =>
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
  have hs' : ∀ t r, Step K h ν (wt K kz r) ((fun t => u (s + t)) (t + 1) r) ((fun t => u (s + t)) t r)
      ((fun t => N (s + t)) t r) := fun t r => hs (s + t) r
  have hP' := fun t => hP (s + t)
  have hyp := hyp_sum K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) (fun t => N (s + t)) M hM1 hM h ν hh hν hs' hP'
  have r := SumGronwallR.half_R K O (cE K ν) _ _ _ hc hc0 h10 hK hb hZ hyp n hB
  have z := TriProj.tri_zP K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) (fun t => N (s + t)) M hM1 hM h ν hh hν
    hs' hP' n
  -- the end-time palinstrophy is one term of the dissipation sum
  have hAn : Le K O.toCone (TriSum.Af K l (wt K kz) (fun t => u (s + t)) n)
      (sumN K (fun t => TriSum.Af K l (wt K kz) (fun t => u (s + t)) (t + 1)) n) := by
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ k =>
      exact ⟨sumN K (fun t => TriSum.Af K l (wt K kz) (fun t => u (s + t)) (t + 1)) k,
        AsumZb.sum_nn K O _ (fun t => hA (t + 1)) k, by
          show K.add (TriSum.Af K l (wt K kz) (fun t => u (s + t)) (k + 1))
              (sumN K (fun t => TriSum.Af K l (wt K kz) (fun t => u (s + t)) (t + 1)) k)
            = K.add (sumN K (fun t => TriSum.Af K l (wt K kz) (fun t => u (s + t)) (t + 1)) k)
              (TriSum.Af K l (wt K kz) (fun t => u (s + t)) (k + 1))
          generalize TriSum.Af K l (wt K kz) (fun t => u (s + t)) (k + 1) = X
          generalize sumN K (fun t => TriSum.Af K l (wt K kz) (fun t => u (s + t)) (t + 1)) k = Y
          lib_ring⟩
  have e1 := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
      (K.mul ν (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) n))))
    (le_mul_nn K O.toCone (K.add h h) _ _ (O.nn_add _ _ hh hh)
      (le_mul_nn K O.toCone (K.mul (K.mul ν ν) (K.mul ν ν)) _ _ (O.nn_sq _) hAn))
  exact le_trans' K O.toCone _ _ _ e1 (le_trans' K O.toCone _ _ _ z (le_trans' K O.toCone _ _ _
    (SumGronwall.le_eq K O _ _
      (congrArg (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0)
        (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0)))
        (sum_b K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t))) n))) r))

/-- cut times σ_0 = 0, σ_{j+1} = σ_j + n_j -/
def cut (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => cut len j + len j

include mul_inv h10 in
/-- **Pieces**: K₀(σ_j) ≤ 2^j·K₀(0) when every piece has the budget 2·Σ b ≤ 4ν³. -/
theorem piece_chainP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (len : Nat → Nat) (hlen : ∀ j, 1 ≤ len j)
    (hB : ∀ j, Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j))
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j)))
      (cE K ν)) :
    ∀ j, Le K O.toCone (K0E K ν h (TriSum.Zf K l (wt K kz) u (cut len j)) (TriSum.Af K l (wt K kz) u (cut len j)))
      (K.mul (pwr K (K.add K.one K.one) j) (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0)))
  | 0 => SumGronwall.le_eq K O _ _ (by
      show K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0)
        = K.mul K.one (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))
      generalize K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0) = X
      lib_ring)
  | j + 1 => by
    have ih := piece_chainP l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 len hlen hB j
    have pc := piece_enstP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 (cut len j) (len j)
      (hlen j) (hB j)
    have ih2 := le_add' K O.toCone _ _ _ _ ih ih
    refine le_trans' K O.toCone _ _ _ pc (le_trans' K O.toCone _ _ _ ih2 (SumGronwall.le_eq K O _ _ ?_))
    show _ = K.mul (K.mul (K.add K.one K.one) (pwr K (K.add K.one K.one) j)) _
    generalize pwr K (K.add K.one K.one) j = P
    generalize K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0) = X
    lib_ring

include mul_inv h10 in
/-- **Enstrophy at the cut times**: 4ν³·Z_{σ_j} ≤ 2^j·K₀(0). -/
theorem piece_ZP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (len : Nat → Nat) (hlen : ∀ j, 1 ≤ len j)
    (hB : ∀ j, Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j))
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j)))
      (cE K ν)) (j : Nat) :
    Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u (cut len j)))
      (K.mul (pwr K (K.add K.one K.one) j) (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : O.nn (TriSum.Af K l (wt K kz) u (cut len j)) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u (cut len j) r))) l
  have d : Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u (cut len j)))
      (K0E K ν h (TriSum.Zf K l (wt K kz) u (cut len j)) (TriSum.Af K l (wt K kz) u (cut len j))) :=
    ⟨K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u (cut len j))),
      O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) hA), by
        show _ = K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
          (K.mul ν (TriSum.Zf K l (wt K kz) u (cut len j)))) _
        show K.add (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) _) _ = _
        lib_ring⟩
  exact le_trans' K O.toCone _ _ _ d
    (piece_chainP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 len hlen hB j)

end Gen
end PieceEnstP

#print axioms PieceEnstP.piece_enstP
#print axioms PieceEnstP.piece_chainP
#print axioms PieceEnstP.piece_ZP
