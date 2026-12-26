/-
  T330 piece 2750. found/Pnp2750 -- H67 path (i), piece K6f-20h: the value-wire round circuit under the P/poly
  hypothesis. With the clipped circuit choice clipF of Pnp2734 (normalized P/poly circuits at m < M and short
  questions, a constant-false gate elsewhere), the value-wire round circuit computes the rounds exactly
  (rounds_circV, from Pnp2743.iter_valV) and has size at most
  sizeC C0 + t0 ((|ys| + 1)(n + 2 + M G + (M + 1) 3 (M + 1)) + |ys| (3 M + 1 + 4 (M + 1) + 4 (n + 1)) + (n + 1)
  + 3 2^(n+1)) with G = Tb (QB + 1 + SC) + (Tb + 1) 3 (hh + 1) (rounds_sizeV, from Pnp2745.thr_GV and
  Pnp2748.iter_sizeV). Unlike Pnp2734.rounds_size, the gadget bound G has no factor t0 3 2^(n+1): with |ys| + 1 = 2^(n+1)
  candidates the circuit is 2^(n+1) poly(n, M, Tb, QB, SC) + t0 3 2^(n+1), linear in the table length.
    * rounds_circV, rounds_sizeV.
  CIC dependence: none.
-/
import found.Pnp2748
namespace Found.Pnp2750
set_option autoImplicit false
open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp2734 (clipF clip_spec clip_lt clip_size)

section
variable (e : Found.Pnp3.PE) (n L l M t0 c hh base : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
  (Cf : Nat -> Nat -> Prod Circ Nat) (hC : Found.Pnp2682.CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf)
  (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
  (y1 : List Bool) (ys : List (List Bool)) (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
include hC hT hyk

/-- **The value-wire round circuit computes the rounds.** -/
theorem rounds_circV (x : Nat -> Bool) (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (y0 : List Bool) (C0 : Circ) :
    (Found.Pnp2743.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).2.map
        (fun p => Found.Pnp2712.readW x (evalC x (Found.Pnp2743.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).1) p.1) =
      Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys)) t0 [] :=
  Found.Pnp2743.iter_valV n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0
    (fun ps hps hpsk y hy m hm => clip_spec e n L l M _ f Cf hC m hm (ps, y) (Found.Pnp2684.qof_lt n t0 f (ps, y) hpsk hy hps))
    x c y0 hx (fun _ _ _ _ _ _ _ => clip_lt _ _ _ _ _) hT hyk t0 C0 [] [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) rfl (Nat.le_of_eq (Nat.zero_add t0))

/-- **The value-wire round circuit is small.** -/
theorem rounds_sizeV (Tb QB SC : Nat) (h1 : 1 ≤ SC)
    (hSC : forall m qd, m < M -> qd < Found.Pnp2684.qlen n t0 + 1 ->
      Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (hTb : forall m, m < M -> (g m).length ≤ Tb)
    (hQB : forall m w, m < M -> w ≤ t0 -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB)
    (C0 : Circ) :
    sizeC (Found.Pnp2743.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).1 ≤
      sizeC C0 + t0 * ((ys.length + 1) * (n + 2 + (M * (Tb * (QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) +
        (M + 1) * (3 * (M + 1)))) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) :=
  Found.Pnp2748.iter_sizeV n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M
    (Tb * (QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) t0
    (fun W ps y m C1 hW hWb hm => Found.Pnp2745.thr_GV n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) W ps y g hh m C1
      t0 Tb QB SC hW hWb (hT m) (hTb m hm) (fun w hw => hQB m w hm hw) (clip_size e n L l M _ f Cf hC SC h1 hSC m _))
    y1 ys hyk t0 C0 [] (fun _ h => nomatch h) (Nat.le_of_eq (Nat.zero_add t0))
end

end Found.Pnp2750

#print axioms Found.Pnp2750.rounds_circV
#print axioms Found.Pnp2750.rounds_sizeV
