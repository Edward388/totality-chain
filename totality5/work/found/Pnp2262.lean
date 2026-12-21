/-
  T330 piece 2262. found/Pnp2262 -- division by the vanishing polynomial of H, in one variable, by
  interpolation (no polynomial long division and no choice).

  For f of degree at most D and disjoint lists H, S with |H| + |S| = D + 1: rF f interpolates f on H, and
  qF f interpolates (f - rF f) / Z_H on S, where Z_H = prodV H is the vanishing polynomial of H. Then
  f = rF f + Z_H * qF f everywhere (div_ok): both sides have degree at most D and agree on the D + 1 points
  of H ++ S (agree_eq, from the interpolation identity Pnp2238.interp_eq). This is the one-coordinate step
  of the honest quotient oracles for the zero test of Pnp2261.
    * mem_app_inv, len_app2, map_pairs_congr, agree_eq, rF, qF, mul_cancel, add_back, polyIn_ev, div_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2261

namespace Found.Pnp2262

set_option autoImplicit false

open DetChain
open LibPoly (ev addP mulP ev_addP ev_mulP Dist)
open Found.Pnp2233 (PolyIn len_addP len_mulP)
open Found.Pnp2237 (prodV prodLin ev_prodLin len_prodLin prodV_zero prodV_nz interp len_interp interp_ok len_mapF)
open Found.Pnp2238 (fst_pairs mem_pairs interp_eq)

theorem mem_app_inv {X : Type} (x : X) : forall l1 l2 : List X, x ∈ l1 ++ l2 -> x ∈ l1 \/ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ t =>
      cases mem_app_inv x l1 l2 t with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr b => exact Or.inr b

theorem len_app2 {X : Type} : forall l1 l2 : List X, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app2 l1 l2, Nat.add_right_comm]

variable {R : Type} (K : CRing R)

theorem map_pairs_congr (f g : R -> R) : forall pts : List R, (forall x, x ∈ pts -> f x = g x) ->
    pts.map (fun x => (x, f x)) = pts.map (fun x => (x, g x))
  | [], _ => rfl
  | x :: pts, h => by
    show (x, f x) :: pts.map (fun x => (x, f x)) = (x, g x) :: pts.map (fun x => (x, g x))
    rw [h x (List.Mem.head _), map_pairs_congr f g pts (fun y hy => h y (List.Mem.tail _ hy))]

/-- Two functions of degree at most D agreeing on D + 1 distinct points agree everywhere. -/
theorem agree_eq (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (D : Nat) (pts : List R) (hd : Dist pts) (hl : pts.length = D + 1) (f g : R -> R)
    (hf : PolyIn K D f) (hg : PolyIn K D g) (hfg : forall x, x ∈ pts -> f x = g x) (t : R) : f t = g t := by
  rw [<- interp_eq K hK h10 inv hinv D pts hd hl f hf t, <- interp_eq K hK h10 inv hinv D pts hd hl g hg t,
    map_pairs_congr f g pts hfg]

/-- The interpolation of f on H. -/
def rF (inv : R -> R) (H : List R) (f : R -> R) (t : R) : R := ev K (interp K inv (H.map (fun x => (x, f x)))) t

/-- The interpolation of (f - rF f) / Z_H on S. -/
def qF (inv : R -> R) (H S : List R) (f : R -> R) (t : R) : R :=
  ev K (interp K inv (S.map (fun s => (s, K.mul (K.add (f s) (K.neg (rF K inv H f s))) (inv (prodV K H s)))))) t

theorem mul_cancel (Z a i : R) (h : K.mul i Z = K.one) : K.mul Z (K.mul a i) = a := by
  rw [K.mul_comm a i, <- K.mul_assoc, K.mul_comm Z i, h, K.one_mul]

theorem add_back (r f : R) : K.add r (K.add f (K.neg r)) = f := by
  rw [K.add_comm f, <- K.add_assoc, K.add_neg, K.zero_add]

theorem polyIn_ev (D : Nat) (p : List R) (h : p.length <= D + 1) : PolyIn K D (fun t => ev K p t) :=
  Exists.intro p (And.intro h (fun _ => rfl))

/-- f = rF f + Z_H * qF f. -/
theorem div_ok (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (H S : List R) (s D : Nat) (hHl : H.length + s = D) (hSl : S.length = s + 1)
    (hH : Dist H) (hS : Dist S) (hpts : Dist (H ++ S)) (hdisj : forall b, b ∈ H -> forall c, c ∈ S -> Not (b = c))
    (f : R -> R) (hf : PolyIn K D f) (t : R) :
    f t = K.add (rF K inv H f t) (K.mul (prodV K H t) (qF K inv H S f t)) := by
  have dH : Dist ((H.map (fun x => (x, f x))).map Prod.fst) := by rw [fst_pairs]; exact hH
  have dS : Dist ((S.map (fun x => (x, K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x))))).map Prod.fst) := by
    rw [fst_pairs]; exact hS
  have lr : (interp K inv (H.map (fun x => (x, f x)))).length <= D + 1 := by
    have h := len_interp K inv (H.map (fun x => (x, f x)))
    rw [len_mapF] at h
    rw [<- hHl]
    exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ s) (Nat.le_succ _))
  have lq : (interp K inv (S.map (fun x => (x, K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x)))))).length <= s + 1 := by
    have h := len_interp K inv (S.map (fun x => (x, K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x)))))
    rw [len_mapF, hSl] at h
    exact h
  have lm := len_mulP K s (prodLin K H) _ H.length (len_prodLin K H) lq
  have lg : (addP K (interp K inv (H.map (fun x => (x, f x))))
      (mulP K (prodLin K H) (interp K inv (S.map (fun x => (x, K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x)))))))).length
      <= D + 1 := by
    rw [<- hHl] at lr
    rw [<- hHl]
    exact len_addP K _ _ _ lr lm
  have hg : PolyIn K D (fun t => K.add (rF K inv H f t) (K.mul (prodV K H t) (qF K inv H S f t))) := by
    refine Exists.intro _ (And.intro lg (fun X => ?_))
    rw [ev_addP, ev_mulP, ev_prodLin]
    rfl
  have hl : (H ++ S).length = D + 1 := by
    rw [len_app2, hSl, <- hHl]
    rfl
  refine agree_eq K hK h10 inv hinv D (H ++ S) hpts hl f _ hf hg (fun x hx => ?_) t
  cases mem_app_inv x H S hx with
  | inl xH =>
    show f x = K.add (rF K inv H f x) (K.mul (prodV K H x) (qF K inv H S f x))
    rw [prodV_zero K x H xH, zero_mul' K, add_zero' K]
    exact (interp_ok K hK h10 inv hinv _ dH (x, f x) (mem_pairs f x H xH)).symm
  | inr xS =>
    show f x = K.add (rF K inv H f x) (K.mul (prodV K H x) (qF K inv H S f x))
    have hz : Not (prodV K H x = K.zero) := prodV_nz K hK h10 x H (fun b hb => hdisj b hb x xS)
    have hq : qF K inv H S f x = K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x)) :=
      interp_ok K hK h10 inv hinv _ dS _ (mem_pairs (fun x => K.mul (K.add (f x) (K.neg (rF K inv H f x))) (inv (prodV K H x))) x S xS)
    rw [hq, mul_cancel K _ _ _ (hinv _ hz), add_back K]

end Found.Pnp2262

#print axioms Found.Pnp2262.mem_app_inv
#print axioms Found.Pnp2262.len_app2
#print axioms Found.Pnp2262.map_pairs_congr
#print axioms Found.Pnp2262.agree_eq
#print axioms Found.Pnp2262.rF
#print axioms Found.Pnp2262.qF
#print axioms Found.Pnp2262.mul_cancel
#print axioms Found.Pnp2262.add_back
#print axioms Found.Pnp2262.polyIn_ev
#print axioms Found.Pnp2262.div_ok
