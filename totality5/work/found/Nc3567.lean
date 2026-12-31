/-
  T330 generated piece Nc3567 (gen_noclock.py from found/Pnp3567, blocks with no clock of Pnp3585). found/Nc3567 -- H67 route (i), step 8f-5c-4: the decider's yes and no answers.
  Take the points allBits (n + 1), the default point d of length n + 1 and the empty start list. If the table f agrees
  with a good vote circuit V of size s0 on every point, the decider's output after N rounds is [true] (out_yes, by
  gap_yes of Pnp2793 and out_dec of Pnp3566). For the parameters of the gap argument there is one seed family g (with
  the seed lengths the decider needs) such that for every table f with no small circuit and no good vote circuit of
  size L, the output is [false] (out_no, by gap_noUT of Pnp2824).
    * pts_len, out_yes, out_no.
  CIC dependence: none.
-/
import found.Nc3566
import found.Pnp2824
import found.Pnp2812
import found.Pnp3585
namespace Found.Nc3567
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp20 (revApp)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp3366 (foldS)
open Found.Nc3415 (itG)
open Found.Pnp3436 (stepH6)
open Found.Pnp3440 (h2)
open Found.Nc3455 (srcF v0F)
open Found.Pnp2673 (pairsOf)
open Found.Pnp3562 (hPf)
open Found.Nc3565 (hOq)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp679 (rdW)

theorem pts_len (n : Nat) (y : List Bool) (h : List.Mem y (allBits (n + 1))) : y.length = n + 1 :=
  Found.Pnp8.allBits_len (n + 1) y (Found.Pnp2673.mem_InL y _ h)

/-- **yes: a table with a good vote circuit gives output true.** -/
theorem out_yes (n L l M c hh s0 : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hd : d.length = n + 1)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (N : Nat)
    (hL : (2 * s0 + 1) * (n + 1 + s0) <= L)
    (V : Prod (List NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y) :
    revApp (hOq d (false :: foldS (Found.Pnp3557.hFs d)
        (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))))
        (srcF d.length f))) [] = [true] := by
  rw [Found.Nc3566.out_dec n L l M c hh g f d hg [] N, hd]
  rw [Found.Pnp2793.gap_yes n s0 L hL f V hV hf _ (Found.Pnp2812.qpts_len n _ d hd (allBits (n + 1)) (pts_len n) N _
    (Found.Pnp2812.firstD_len f _ d (n + 1) hd (allBits (n + 1)) (pts_len n)))]

/-- **no: one seed family for which every hard table gives output false.** -/
theorem out_no (n k h E s0 L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh N : Nat) (hc : 1 <= c) (hkk : kk + 1 = hh + hh)
    (hNN : (Found.Pnp2806.qbL (Found.Pnp2655.pairsW (allBits (n + 1)) N)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c <= pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l <= (E + 1) ^ l) (d : List Bool)
    (hRl : (2 ^ L) ^ l <= 2 ^ N) (hl : 2 * (pow2 c * pow2 c * 2) + 1 <= 2 ^ l)
    (hd : d.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) <= L) :
    Exists fun g : Nat -> List (List Bool) => (forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\
      forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length <= 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y (allBits (n + 1)) /\ votes y V ≠ f y) ->
      revApp (hOq d (false :: foldS (Found.Pnp3557.hFs d)
        (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))))
        (srcF d.length f))) [] = [false] :=
  match Found.Pnp2824.gap_noUT n k h E s0 L (allBits (n + 1)) (pts_len n) hkh hN l c M kk hh N hc hkk hNN hM hb d d hRl hl hd hL with
  | ⟨g, hT, hg⟩ => ⟨g, hT, fun f hno hno2 => by
      have hg' : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length := fun m hm z hz => by
        rw [hT m hm z hz]; exact Nat.le_add_right _ _
      rw [Found.Nc3566.out_dec n L l M c hh g f d hg' [] N, hd, hg f hno hno2]⟩

end Found.Nc3567

#print axioms Found.Nc3567.pts_len
#print axioms Found.Nc3567.out_yes
#print axioms Found.Nc3567.out_no
