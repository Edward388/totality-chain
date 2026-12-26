/-
  T330 piece 2837. found/Pnp2837 -- W53s attack (b1b), step b1b-2b: the mod 2 colour everywhere gives an exponential bound.
  If the mod 2 colour cut2 (Pnp2832) holds at every input with a zero, then AND_n is c xor (XOR of the gates) with
  c = not (parity of the all-ones count): the parity of the count is the XOR of the gates (Pnp2590.par_cnt), and the
  colour says the parity flips. So the closed MOD_2 case Pnp2586.w53f_pow2 applies: for n = 2^(a+1), 2^a = r + 2,
  4^r <= 3^r (t (3 + 6n) + 1) (mono2_exp). With mono3_exp (Pnp2835) both one-colour cases of W53col are closed.
    * par_of_md2, md2_ne_par, mono2_exp.
  CIC dependence: none.
-/
import found.Pnp2836
namespace Found.Pnp2837
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate xorG)
open Found.Pnp2583 (par)
open Found.Pnp2589 (cnt)

theorem par_of_md2 (a b : Nat) (h : par a = par b) : md 2 a = md 2 b := by
  cases Found.Pnp2590.md2_step a with
  | inl ha =>
    cases Found.Pnp2590.md2_step b with
    | inl hb => rw [ha.1, hb.1]
    | inr hb => rw [ha.2, hb.2] at h; exact nomatch h
  | inr ha =>
    cases Found.Pnp2590.md2_step b with
    | inl hb => rw [ha.2, hb.2] at h; exact nomatch h
    | inr hb => rw [ha.1, hb.1]

theorem md2_ne_par (a b : Nat) (h : Not (md 2 a = md 2 b)) : xor (!(par b)) (par a) = false := by
  cases ha : par a with
  | true => cases hb : par b with
    | true => exact absurd (par_of_md2 a b (ha.trans hb.symm)) h
    | false => rfl
  | false => cases hb : par b with
    | true => rfl
    | false => exact absurd (par_of_md2 a b (ha.trans hb.symm)) h

/-- **Colour mod 2 at every input with a zero forces exponentially many gates.** -/
theorem mono2_exp (a r : Nat) (hr : 2 ^ a = r + 2) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (h2 : forall y, LibAccDagAnd.andB y (2 ^ (a + 1)) = false -> Found.Pnp2832.cut2 (2 ^ (a + 1)) gs y = true) :
    4 ^ r ≤ 3 ^ r * (gs.length * (3 + 6 * 2 ^ (a + 1)) + 1) :=
  Found.Pnp2586.w53f_pow2 a r hr (!(par (cnt (2 ^ (a + 1)) (fun _ => true) gs))) gs hp (fun x => by
    rw [← Found.Pnp2590.par_cnt]
    cases hx : LibAccDagAnd.andB x (2 ^ (a + 1)) with
    | true =>
      rw [Found.Pnp2835.cnt_one _ gs x hx]
      cases par (cnt (2 ^ (a + 1)) (fun _ => true) gs) <;> rfl
    | false =>
      have c := h2 x hx
      unfold Found.Pnp2832.cut2 at c
      cases hb : Nat.beq (md 2 (cnt (2 ^ (a + 1)) x gs)) (md 2 (cnt (2 ^ (a + 1)) (fun _ => true) gs)) with
      | false => exact md2_ne_par _ _ (Found.Pnp2832.ne_of_beq_false _ _ hb)
      | true => rw [hb] at c; exact nomatch c)

end Found.Pnp2837

#print axioms Found.Pnp2837.par_of_md2
#print axioms Found.Pnp2837.md2_ne_par
#print axioms Found.Pnp2837.mono2_exp
