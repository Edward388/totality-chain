/-
  T333 piece Mot103. found/Mot103 -- tools for the Nullstellensatz step over any coefficient ring:
  evaluating the resultant system at t (evRK), the combination g_0 + t g_1 + ... lies in the ideal
  of the g_j (comb_inK), ideals move along ring maps (in_map) and into larger ideals (in_sub), and
  fitL n l cuts or pads a coefficient list to length n (fit_len, fit_ext).
    * fitL; evRK, scal_mulK, step_mkK, comb_inK, dot_hom, in_map, in_sub, fit_len, coef_fit, fit_ext.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot102

namespace Found.Mot103

open DetChain (CRing add_zero' mul_zero)
open Found.Mot53 (res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR scal mulR coef_add add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest mk mk_eq mk_val ext_mk polRing)
open Found.Mot61 (evH)
open Found.Mot62 (cH X)
open Found.Mot78 (combK evX map_back lift_back map_comb)
open Found.Mot86 (dotI InI in_zero in_head in_tail in_add in_mul)
open Found.Mot94 (hd0 tl0)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem evRK (f : List R) (gs : List (List R)) (n N : Nat) (t : R) :
    (evH K Z t).f (res (polRing K Z) (f.map (cH K Z).f)
      (combK (polRing K Z) (X K Z) (gs.map (fun g => g.map (cH K Z).f))) n N) = res K f (combK K t gs) n N := by
  rw [Found.Mot56.res_map (polRing K Z) K (evH K Z t), map_back K Z t f, map_comb (polRing K Z) K (evH K Z t),
    evX K Z t, lift_back K Z t gs]

theorem scal_mulK (t : R) (c : List R) : Ext K (scal K t c) (mulR K [t] c) := fun i => by
  show coef K (scal K t c) i = coef K (addR K (scal K t c) [K.zero]) i
  rw [coef_add]
  have z : coef K [K.zero] i = K.zero := by cases i <;> rfl
  rw [z, add_zero']

theorem step_mkK (t : R) (g c : List R) :
    mk K Z (addR K g (scal K t c)) = (polRing K Z).add (mk K Z g) ((polRing K Z).mul ((cH K Z).f t) (mk K Z c)) :=
  mk_eq K Z _ _ (add_congr K _ _ _ _ (ext_symm K _ _ (ext_mk K Z g))
    (ext_trans K _ _ _ (scal_mulK K t c)
      (ext_trans K _ _ _ (mul_congr_l K c _ _ (ext_symm K _ _ (ext_mk K Z [t])))
        (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_symm K _ _ (ext_mk K Z c)) _) (ext_symm K _ _ (ext_mk K Z _))))))

theorem comb_inK (t : R) : forall gs : List (List R), InI (polRing K Z) (gs.map (mk K Z)) (mk K Z (combK K t gs))
  | [] => by
    show InI (polRing K Z) [] (mk K Z [])
    rw [mk_val K Z (polRing K Z).zero |> fun e => (e : mk K Z [] = (polRing K Z).zero)]
    exact in_zero _ []
  | g :: gs => by
    show InI (polRing K Z) (mk K Z g :: gs.map (mk K Z)) (mk K Z (addR K g (scal K t (combK K t gs))))
    rw [step_mkK K Z]
    exact in_add _ _ _ _ (in_head _ _ _) (in_tail _ _ _ _ (in_mul _ _ _ _ (comb_inK t gs)))

end

section
variable {R S : Type} (K : CRing R) (L : CRing S) (phi : RHom K L)

theorem dot_hom : forall (gens cs : List R), phi.f (dotI K gens cs) = dotI L (gens.map phi.f) (cs.map phi.f)
  | [], _ => phi.zero
  | _ :: _, [] => phi.zero
  | g :: gs, c :: cs => by
    show phi.f (K.add (K.mul g c) (dotI K gs cs)) = L.add (L.mul (phi.f g) (phi.f c)) (dotI L (gs.map phi.f) (cs.map phi.f))
    rw [phi.add, phi.mul, dot_hom gs cs]

/-- Ideals move along ring maps. -/
theorem in_map (gens : List R) (p : R) (h : InI K gens p) : InI L (gens.map phi.f) (phi.f p) := by
  have ⟨cs, e⟩ := h
  exact ⟨cs.map phi.f, by rw [e, dot_hom]⟩

end

section
variable {R : Type} (K : CRing R)

/-- A combination of members of an ideal lies in the ideal. -/
theorem in_sub (gens : List R) : forall (gens' cs : List R), (forall g, g ∈ gens' -> InI K gens g) ->
    InI K gens (dotI K gens' cs)
  | [], _, _ => in_zero K gens
  | _ :: _, [], _ => in_zero K gens
  | g :: gs, c :: cs, h => by
    show InI K gens (K.add (K.mul g c) (dotI K gs cs))
    rw [K.mul_comm]
    exact in_add K _ _ _ (in_mul K _ _ _ (h g (List.Mem.head _))) (in_sub gens gs cs (fun g' hg => h g' (List.Mem.tail _ hg)))

theorem in_sub' (gens gens' : List R) (p : R) (h : forall g, g ∈ gens' -> InI K gens g) (hp : InI K gens' p) :
    InI K gens p := by
  have ⟨cs, e⟩ := hp
  rw [e]
  exact in_sub K gens gens' cs h

/-- Cut or pad to length n. -/
def fitL : Nat -> List R -> List R
  | 0, _ => []
  | n + 1, l => hd0 K l :: fitL n (tl0 l)

theorem fit_len : forall (n : Nat) (l : List R), (fitL K n l).length = n
  | 0, _ => rfl
  | n + 1, l => congrArg Nat.succ (fit_len n (tl0 l))

theorem coef_fit : forall (n : Nat) (l : List R) (j : Nat), j < n -> coef K (fitL K n l) j = coef K l j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], 0, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, [], j + 1, h => (coef_fit n [] j (Nat.lt_of_succ_lt_succ h))
  | n + 1, _ :: l, j + 1, h => coef_fit n l j (Nat.lt_of_succ_lt_succ h)

theorem coef_fit_hi : forall (n : Nat) (l : List R) (j : Nat), n <= j -> coef K (fitL K n l) j = K.zero
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, l, j + 1, h => coef_fit_hi n (tl0 l) j (Nat.le_of_succ_le_succ h)

/-- If the coefficients from n on vanish, cutting to length n keeps the polynomial. -/
theorem fit_ext (n : Nat) (l : List R) (h : forall j, n <= j -> coef K l j = K.zero) : Ext K (fitL K n l) l := fun j => by
  cases Nat.lt_or_ge j n with
  | inl hj => exact coef_fit K n l j hj
  | inr hj => rw [coef_fit_hi K n l j hj, h j hj]

end

end Found.Mot103

#print axioms Found.Mot103.evRK
#print axioms Found.Mot103.scal_mulK
#print axioms Found.Mot103.step_mkK
#print axioms Found.Mot103.comb_inK
#print axioms Found.Mot103.dot_hom
#print axioms Found.Mot103.in_map
#print axioms Found.Mot103.in_sub
#print axioms Found.Mot103.in_sub'
#print axioms Found.Mot103.fit_len
#print axioms Found.Mot103.coef_fit
#print axioms Found.Mot103.coef_fit_hi
#print axioms Found.Mot103.fit_ext
