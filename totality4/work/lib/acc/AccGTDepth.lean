/-
  lib/acc/AccGTDepth.lean — T46 shared library, P vs NP cell 5' (round 1647, MixLB route (f2), step 3): layered
  MOD_p circuits over MOD_m-type gates (Grolmusz–Tardos Theorem 2.4, SIAM J. Comput. 29 (2000), p. 1212, done
  deterministically and by hand). The circuit layC has bottom gates h j (residue mod m of the form b j) and l
  layers of MOD_p gates (layer i: Sz i gates, shifts cc i, wire multiplicities ww i). bottom_rep: the bottom is a
  RepU with one term over one form; depth_rep: layer l is a RepU with Tsz l terms over k^l forms (tz l)
  (AccGTLayer.layer_rep, induction). layers_exp: if the top gate computes MOD_r on (m + r B'') p^j variables
  (r | B'', r not dividing m p^j) and m^(tz l) (m - 1) < m + r B'', then (D - 1)^L Tsz l >= D^L with L = p^j,
  D = cB (m + r B'') m: the number of terms, hence the circuit size, is exponential in L for fixed p, m, l;
  m may be composite. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTLayer

namespace LibAccGTDepth
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer
open LibAccCoverB (sumN)

def hdN : List Nat → Nat
  | [] => 0
  | r :: _ => r

/-- the layered circuit. -/
def layC (k m N : Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, j, x => h j (md m (linF (b j) x N))
  | l + 1, u, x => layF k (Sz l) (cc l) (ww l) (layC k m N Sz cc ww h b l) u x

/-- number of terms at layer l. -/
def Tsz (k : Nat) (Sz : Nat → Nat) : Nat → Nat
  | 0 => 1
  | l + 1 => (Tsz k Sz l * Sz l + 1) ^ k + 1

/-- number of forms per term at layer l. -/
def tz (k : Nat) : Nat → Nat
  | 0 => 1
  | l + 1 => k * tz k l

theorem bottom_rep (k m N : Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) :
    RepU k m N 1 1 (fun j x => h j (md m (linF (b j) x N))) := by
  refine ⟨fun j _ l => ((bv (h j (hdN l)) : Nat) : Int), fun j _ => b j, fun _ _ => 0, fun j x => ?_⟩
  show ((bv (h j (md m (linF (b j) x N))) : Nat) : Int) =
    0 + ((bv (h j (md m (linF (b j) x N))) : Nat) : Int) + ((k + 1 : Nat) : Int) * 0
  generalize ((bv (h j (md m (linF (b j) x N))) : Nat) : Int) = A
  generalize ((k + 1 : Nat) : Int) = P
  lib_int

/-- **every layer is a mod-p sum of Tsz l terms over tz l forms.** -/
theorem depth_rep (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N : Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) :
    ∀ l, RepU k m N (Tsz k Sz l) (tz k l) (layC k m N Sz cc ww h b l)
  | 0 => bottom_rep k m N h b
  | l + 1 => layer_rep k hk hp m N (Tsz k Sz l) (tz k l) (Sz l) (cc l) (ww l) (layC k m N Sz cc ww h b l)
      (repU_repF k m N _ _ (Sz l) _ (depth_rep k hk hp m N Sz cc ww h b l))

/-- **layered MOD_p circuits over MOD_m gates need exponentially many terms for MOD_r.** -/
theorem layers_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (hB : m ^ tz k l * (m - 1) < m + r * B'')
    (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (h : Nat → Nat → Bool)
    (b : Nat → Nat → Nat)
    (hf : ∀ x : Nat → Bool, layC k m ((m + r * B'') * L) Sz cc ww h b l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * Tsz k Sz l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  obtain ⟨g, a, K, hg⟩ := depth_rep k hk hp m ((m + r * B'') * L) Sz cc ww h b l
  refine LibAccGTSym.modr_size_exp k hp hk m hm (tz k l) (Tsz k Sz l) B'' j L r hL hr0 hr hB (a 0) (g 0) (K 0)
    (fun x => ?_)
  rw [← hg 0 x, hf x, bv_cast]
  rfl

end LibAccGTDepth

#print axioms LibAccGTDepth.bottom_rep
#print axioms LibAccGTDepth.depth_rep
#print axioms LibAccGTDepth.layers_exp
