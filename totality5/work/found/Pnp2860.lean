/-
  T330 piece 2860. found/Pnp2860 -- W53s attack (X3), path (M1): the rank filter.
  The even-zero-count condition is F_2-linear in the masks: the zero count inside mu XOR nu is even exactly when the
  counts inside mu and nu have the same parity (zpm_xor). So if every gate mask is (below m) an XOR combination of a
  basis list bs, the filter of bs lies inside the filter of the gate masks (allZ_span), and w53_gm improves to
  2^m <= 2^rho (1 + K + K^2) with rho = |bs| (w53_rank). The step to a superpolynomial bound needs rho = o(m) after a
  restriction (path M2).
    * zpm_cg, zero, xorM, zpm_zero, zpm_xor, comb, zpm_comb, InSpan, allZ_span, w53_rank.
  CIC dependence: none.
-/
import found.Pnp2858
namespace Found.Pnp2860
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2852 (zpm allZ allZ_mem)
open Found.Pnp2854 (gm mk mem_gm)

theorem zpm_cg (mu nu x : Nat -> Bool) : forall m, (forall i, i < m -> mu i = nu i) -> zpm mu x m = zpm nu x m
  | 0, _ => rfl
  | m + 1, h => by
    show cond (mu m) (cond (x m) (zpm mu x m) (!zpm mu x m)) (zpm mu x m) =
      cond (nu m) (cond (x m) (zpm nu x m) (!zpm nu x m)) (zpm nu x m)
    rw [h m (Nat.lt_succ_self m), zpm_cg mu nu x m (fun i hi => h i (Nat.lt_succ_of_lt hi))]

def zero : Nat -> Bool := fun _ => false

def xorM (mu nu : Nat -> Bool) : Nat -> Bool := fun i => xor (mu i) (nu i)

theorem zpm_zero (x : Nat -> Bool) : forall m, zpm zero x m = true
  | 0 => rfl
  | m + 1 => zpm_zero x m

/-- **Parity of zeros is additive over XOR of masks.** -/
theorem zpm_xor (mu nu x : Nat -> Bool) : forall m, zpm (xorM mu nu) x m = (zpm mu x m == zpm nu x m)
  | 0 => rfl
  | m + 1 => by
    show cond (xor (mu m) (nu m)) (cond (x m) (zpm (xorM mu nu) x m) (!zpm (xorM mu nu) x m)) (zpm (xorM mu nu) x m) =
      (cond (mu m) (cond (x m) (zpm mu x m) (!zpm mu x m)) (zpm mu x m) == cond (nu m) (cond (x m) (zpm nu x m) (!zpm nu x m)) (zpm nu x m))
    rw [zpm_xor mu nu x m]
    generalize zpm mu x m = A
    generalize zpm nu x m = B
    generalize mu m = u
    generalize nu m = v
    generalize x m = c
    cases A <;> cases B <;> cases u <;> cases v <;> cases c <;> rfl

/-- The XOR of the masks of bs chosen by cs. -/
def comb : List (Nat -> Bool) -> List Bool -> Nat -> Bool
  | [], _ => zero
  | _ :: _, [] => zero
  | b :: bs, c :: cs => cond c (xorM b (comb bs cs)) (comb bs cs)

theorem zpm_comb (x : Nat -> Bool) (m : Nat) : forall (bs : List (Nat -> Bool)) (cs : List Bool),
    allZ m x bs = true -> zpm (comb bs cs) x m = true
  | [], _, _ => zpm_zero x m
  | _ :: _, [], _ => zpm_zero x m
  | b :: bs, c :: cs, h => by
    have hb : zpm b x m = true := allZ_mem m x (b :: bs) h b (.head _)
    have hr : allZ m x bs = true := Found.Pnp2832.and_r _ _ h
    cases c with
    | false => exact zpm_comb x m bs cs hr
    | true =>
      show zpm (xorM b (comb bs cs)) x m = true
      rw [zpm_xor, hb, zpm_comb x m bs cs hr]
      rfl

/-- Every gate mask is, below m, an XOR combination of bs. -/
def InSpan (m : Nat) (bs : List (Nat -> Bool)) (gs : List Gate) : Prop :=
  forall g, List.Mem g gs -> Exists fun cs : List Bool => forall i, i < m -> mk g.1 i = comb bs cs i

theorem allZ_span (m : Nat) (bs : List (Nat -> Bool)) (gs : List Gate) (hsp : InSpan m bs gs) (x : Nat -> Bool)
    (h : allZ m x bs = true) : allZ m x (gm gs) = true := by
  refine Found.Pnp2858.allZ_of_mem m x (gm gs) (fun mu hmu => ?_)
  have key : forall gs' : List Gate, (forall g, List.Mem g gs' -> List.Mem g gs) -> forall mu, List.Mem mu (gm gs') -> zpm mu x m = true := by
    intro gs'
    induction gs' with
    | nil => intro _ mu hm; exact nomatch hm
    | cons g gs' ih =>
      intro hsub mu hm
      cases hm with
      | head =>
        obtain ⟨cs, hcs⟩ := hsp g (hsub g (.head _))
        rw [zpm_cg (mk g.1) (comb bs cs) x m hcs]
        exact zpm_comb x m bs cs h
      | tail _ h' => exact ih (fun g hg => hsub g (.tail _ hg)) mu h'
  exact key gs (fun g hg => hg) mu hmu

/-- **The rank filter: 2^m <= 2^rho (1 + K + K^2) with rho = |bs|.** -/
theorem w53_rank (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hs : Found.Pnp2678.Sep m gs) (bs : List (Nat -> Bool)) (hsp : InSpan m bs gs)
    (h2 : forall y, allZ m y (gm gs) = true -> LibAccDagAnd.andB y m = false -> Found.Pnp2832.cut2 m gs y = false) :
    2 ^ m ≤ 2 ^ bs.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) :=
  Found.Pnp2852.w53_par m gs hp bs (fun y hy hA => by
    have hz : allZ m y bs = true := Found.Pnp2858.allZ_of_mem m y bs hy
    cases Found.Pnp2832.sep_or m gs hs y hA with
    | inl hc => rw [h2 y (allZ_span m bs gs hsp y hz) hA] at hc; exact nomatch hc
    | inr hc => exact hc)

end Found.Pnp2860

#print axioms Found.Pnp2860.zpm_cg
#print axioms Found.Pnp2860.zpm_zero
#print axioms Found.Pnp2860.zpm_xor
#print axioms Found.Pnp2860.zpm_comb
#print axioms Found.Pnp2860.allZ_span
#print axioms Found.Pnp2860.w53_rank
