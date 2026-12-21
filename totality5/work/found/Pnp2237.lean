/-
  T330 piece 2237. found/Pnp2237 -- Newton interpolation over an integral domain with an inverse for
  nonzero elements (gap reduction, window 5 side: the honest sum-check prover computes its round
  polynomials from values, with no choice).

  prodV pts x is the product of (x - a) over a in pts; prodLin pts is its coefficient list (ev_prodLin,
  at most |pts| + 1 coefficients). It vanishes at the points (prodV_zero) and nowhere else when 1 is not 0
  (prodV_nz, NoZD). interp inv pv is the Newton form over a point-value list: for the first point (x, y)
  it adds c * prodLin(rest) to the interpolant q of the rest, with c = (y - q(x)) * inv(prodV rest x). It
  has at most |pv| coefficients (len_interp) and takes the given values at the given points when the
  points are distinct (interp_ok; the inverse is a parameter with inv a * a = 1 for nonzero a).
    * prodV, prodLin, ev_prodLin, len_prodLin, prodV_zero, prodV_nz, len_mapF, mem_fst, interp, len_interp,
      interp_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2236

namespace Found.Pnp2237

set_option autoImplicit false

open DetChain
open LibPoly (ev addP mulC mulP ev_addP ev_mulP ev_mulC Dist)
open Found.Pnp2233 (len_addP len_mulC len_mulP)

variable {R : Type} (K : CRing R)

def prodV : List R -> R -> R
  | [], _ => K.one
  | a :: l, x => K.mul (K.add x (K.neg a)) (prodV l x)

def prodLin : List R -> List R
  | [] => [K.one]
  | a :: l => mulP K [K.neg a, K.one] (prodLin l)

theorem ev_prodLin (x : R) : forall l : List R, ev K (prodLin K l) x = prodV K l x
  | [] => by
    show K.add K.one (K.mul x K.zero) = K.one
    rw [mul_zero K, add_zero' K]
  | a :: l => by
    show ev K (mulP K [K.neg a, K.one] (prodLin K l)) x = K.mul (K.add x (K.neg a)) (prodV K l x)
    rw [ev_mulP K x, ev_prodLin x l]
    show K.mul (K.add (K.neg a) (K.mul x (K.add K.one (K.mul x K.zero)))) (prodV K l x) = _
    lib_ring

theorem len_prodLin : forall l : List R, (prodLin K l).length <= l.length + 1
  | [] => Nat.le_refl 1
  | a :: l => by
    show (mulP K [K.neg a, K.one] (prodLin K l)).length <= l.length + 1 + 1
    have h := len_mulP K l.length [K.neg a, K.one] (prodLin K l) 1 (Nat.le_refl 2) (len_prodLin l)
    rw [Nat.add_comm 1 l.length] at h
    exact h

theorem prodV_zero (x : R) : forall l : List R, x ∈ l -> prodV K l x = K.zero
  | [], h => nomatch h
  | a :: l, h => by
    show K.mul (K.add x (K.neg a)) (prodV K l x) = K.zero
    cases h with
    | head => rw [K.add_neg, zero_mul' K]
    | tail _ t => rw [prodV_zero x l t, mul_zero K]

theorem prodV_nz (hK : NoZD K) (h10 : Not (K.one = K.zero)) (x : R) :
    forall l : List R, (forall b, b ∈ l -> Not (b = x)) -> Not (prodV K l x = K.zero)
  | [], _, e => h10 e
  | a :: l, h, e => by
    cases hK _ _ e with
    | inl z => exact h a (List.Mem.head l) (Found.Pnp2228.sub_zero_eq K x a z).symm
    | inr z => exact prodV_nz hK h10 x l (fun b hb => h b (List.Mem.tail a hb)) z

theorem len_mapF {α β : Type} (f : α -> β) : forall l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapF f l)

theorem mem_fst {α β : Type} (q : α × β) : forall l : List (α × β), q ∈ l -> q.1 ∈ l.map Prod.fst
  | [], h => nomatch h
  | p :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ t => exact List.Mem.tail p.1 (mem_fst q l t)

/-- Newton interpolation over a point-value list. -/
def interp (inv : R -> R) : List (R × R) -> List R
  | [] => []
  | p :: rest => addP K (interp inv rest)
      (mulC K (K.mul (K.add p.2 (K.neg (ev K (interp inv rest) p.1))) (inv (prodV K (rest.map Prod.fst) p.1)))
        (prodLin K (rest.map Prod.fst)))

theorem len_interp (inv : R -> R) : forall pv : List (R × R), (interp K inv pv).length <= pv.length
  | [] => Nat.le_refl 0
  | p :: rest => by
    show (addP K (interp K inv rest) (mulC K _ (prodLin K (rest.map Prod.fst)))).length <= rest.length + 1
    apply len_addP K
    · exact Nat.le_trans (len_interp inv rest) (Nat.le_succ _)
    · rw [len_mulC K]
      have h := len_prodLin K (rest.map Prod.fst)
      rw [len_mapF] at h
      exact h

theorem interp_ok (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one) :
    forall pv : List (R × R), Dist (pv.map Prod.fst) -> forall q, q ∈ pv -> ev K (interp K inv pv) q.1 = q.2
  | [], _, _, h => nomatch h
  | p :: rest, hd, q, hq => by
    have ev_eq : forall z, ev K (interp K inv (p :: rest)) z =
        K.add (ev K (interp K inv rest) z)
          (K.mul (K.mul (K.add p.2 (K.neg (ev K (interp K inv rest) p.1))) (inv (prodV K (rest.map Prod.fst) p.1)))
            (prodV K (rest.map Prod.fst) z)) := fun z => by
      show ev K (addP K _ _) z = _
      rw [ev_addP K z, ev_mulC K, ev_prodLin K]
    rw [ev_eq]
    cases hq with
    | head =>
      have hP := prodV_nz K hK h10 p.1 (rest.map Prod.fst) hd.1
      have hi := hinv _ hP
      generalize prodV K (rest.map Prod.fst) p.1 = P at hi
      generalize ev K (interp K inv rest) p.1 = Q
      have e : K.add Q (K.mul (K.mul (K.add p.2 (K.neg Q)) (inv P)) P) =
          K.add Q (K.mul (K.add p.2 (K.neg Q)) (K.mul (inv P) P)) := by rw [K.mul_assoc]
      rw [e, hi]
      show K.add Q (K.mul (K.add p.2 (K.neg Q)) K.one) = p.2
      lib_ring
    | tail _ t =>
      rw [prodV_zero K q.1 (rest.map Prod.fst) (mem_fst q rest t), mul_zero K, add_zero' K]
      exact interp_ok hK h10 inv hinv rest hd.2 q t

end Found.Pnp2237

#print axioms Found.Pnp2237.prodV
#print axioms Found.Pnp2237.prodLin
#print axioms Found.Pnp2237.ev_prodLin
#print axioms Found.Pnp2237.len_prodLin
#print axioms Found.Pnp2237.prodV_zero
#print axioms Found.Pnp2237.prodV_nz
#print axioms Found.Pnp2237.len_mapF
#print axioms Found.Pnp2237.mem_fst
#print axioms Found.Pnp2237.interp
#print axioms Found.Pnp2237.len_interp
#print axioms Found.Pnp2237.interp_ok
