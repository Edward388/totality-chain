/-
  T330 piece 2238. found/Pnp2238 -- the explicit honest sum-check prover (gap reduction, window 5 side).

  interp_eq: a function of degree at most d (PolyIn) is recovered everywhere by interpolating its values
  at d + 1 distinct points (the difference with any coefficient list for it has d + 1 roots and at most
  d + 1 coefficients, LibPoly.allZ_of_roots). honest inv pts m W pre: after the random prefix pre the
  prover interpolates the round function X |-> sumB (W (pre, X, _)) at the points pts. If W has degree at
  most d in every coordinate (PerVar) and pts are d + 1 distinct points, the honest prover sends the true
  round polynomials (honest_round: RoundF), so with the true claim the verifier accepts every random
  string (sc_honest, from Pnp2232.sc_complete). No choice principle: the prover is a computed function.
    * fst_pairs, mem_pairs, interp_eq, honest, honest_round, sc_honest.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2237

namespace Found.Pnp2238

set_option autoImplicit false

open DetChain
open LibPoly (ev Dist allZ_of_roots)
open Found.Pnp2226 (sumB)
open Found.Pnp2230 (dP ev_dP len_dP ev_allZ)
open Found.Pnp2231 (accS)
open Found.Pnp2232 (RoundF sc_complete)
open Found.Pnp2233 (PolyIn polyIn_sumB PerVar)
open Found.Pnp2237 (interp len_interp interp_ok len_mapF)

theorem fst_pairs {α β : Type} (f : α -> β) : forall l : List α, (l.map (fun x => (x, f x))).map Prod.fst = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (fst_pairs f l)

theorem mem_pairs {α β : Type} (f : α -> β) (x : α) : forall l : List α, x ∈ l -> (x, f x) ∈ l.map (fun x => (x, f x))
  | [], h => nomatch h
  | y :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ t => exact List.Mem.tail (y, f y) (mem_pairs f x l t)

variable {R : Type} (K : CRing R)

theorem interp_eq (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (d : Nat) (pts : List R) (hd : Dist pts) (hl : pts.length = d + 1) (f : R -> R) (hf : PolyIn K d f) :
    forall X, ev K (interp K inv (pts.map (fun x => (x, f x)))) X = f X := by
  have ⟨p, hp, hpe⟩ := hf
  have hd' : Dist ((pts.map (fun x => (x, f x))).map Prod.fst) := by rw [fst_pairs]; exact hd
  have hip : (interp K inv (pts.map (fun x => (x, f x)))).length <= d + 1 := by
    have h := len_interp K inv (pts.map (fun x => (x, f x)))
    rw [len_mapF, hl] at h
    exact h
  have hz := allZ_of_roots K hK pts (dP K (interp K inv (pts.map (fun x => (x, f x)))) p) hd
    (by rw [hl]; exact len_dP K _ p (d + 1) hip hp)
    (fun x hx => by
      rw [ev_dP K x, interp_ok K hK h10 inv hinv _ hd' (x, f x) (mem_pairs f x pts hx), hpe x]
      exact K.add_neg (f x))
  intro X
  have e := ev_allZ K X _ hz
  rw [ev_dP K X, hpe X] at e
  exact Found.Pnp2228.sub_zero_eq K _ _ e

/-- The honest prover: interpolate the round function at the points pts. -/
def honest (inv : R -> R) (pts : List R) : Nat -> (List R -> R) -> List R -> List R
  | 0, _, _ => []
  | m + 1, W, [] => interp K inv (pts.map (fun X => (X, sumB K m (fun xs => W (X :: xs)))))
  | m + 1, W, r :: pre => honest inv pts m (fun xs => W (r :: xs)) pre

theorem honest_round (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (d : Nat) (pts : List R) (hd : Dist pts) (hl : pts.length = d + 1) :
    forall (m : Nat) (W : List R -> R), PerVar K d m W -> RoundF K d m W (honest K inv pts m W)
  | 0, _, _ => True.intro
  | m + 1, W, h => And.intro
      (by
        show (interp K inv (pts.map (fun X => (X, sumB K m (fun xs => W (X :: xs)))))).length <= d + 1
        have t := len_interp K inv (pts.map (fun X => (X, sumB K m (fun xs => W (X :: xs)))))
        rw [len_mapF, hl] at t
        exact t)
      (And.intro
        (interp_eq K hK h10 inv hinv d pts hd hl _ (polyIn_sumB K d m (fun X xs => W (X :: xs)) h.1))
        (fun r => honest_round hK h10 inv hinv d pts hd hl m (fun xs => W (r :: xs)) (h.2 r)))

/-- With the true claim, the honest prover is accepted at every random string. -/
theorem sc_honest (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (d : Nat) (pts : List R) (hd : Dist pts) (hl : pts.length = d + 1)
    (m : Nat) (W : List R -> R) (h : PerVar K d m W) (rs : List R) (hr : rs.length = m) :
    accS K deq d m W (honest K inv pts m W) (sumB K m W) rs = true :=
  sc_complete K deq hdeq d m W _ (honest_round K hK h10 inv hinv d pts hd hl m W h) rs hr

end Found.Pnp2238

#print axioms Found.Pnp2238.fst_pairs
#print axioms Found.Pnp2238.mem_pairs
#print axioms Found.Pnp2238.interp_eq
#print axioms Found.Pnp2238.honest
#print axioms Found.Pnp2238.honest_round
#print axioms Found.Pnp2238.sc_honest
