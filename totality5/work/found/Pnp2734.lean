/-
  T330 piece 2734. found/Pnp2734 -- H67 path (i), piece K6f-19b: the round circuit under the P/poly hypothesis.
  From the bounded circuit choice Cf of the P/poly hypothesis (Pnp2682.CSpecB, at m < M and questions shorter than
  qlen n t0 + 1) the clipped choice clipF keeps the normalized circuit nrm (Cf m qd) (Pnp2732) there and puts the
  one-gate constant false circuit everywhere else, so it is small at every m and qd (clip_size). It meets the local
  spec and the output bound on every question the rounds ask (clip_spec, with Pnp2684.qof_lt). So the t0-round
  circuit of Pnp2722 built from clipF Cf computes exactly the rounds iterP (amin (ctrH ps)) t0 [] (rounds_circ,
  from Pnp2731.iter_valL) and has size at most sizeC C0 + t0 Rc(Gc) (rounds_size, from Pnp2733.iter_sizeB and
  Pnp2725.thr_G), with no assumption on Cf other than CSpecB.
    * clipF, clip_lt, clip_size, clip_spec, rounds_circ, rounds_size.
  CIC dependence: none.
-/
import found.Pnp2733
namespace Found.Pnp2734
set_option autoImplicit false
open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp2732 (nrm)

/-- The clipped choice: the normalized circuit at m < M and qd < Qb, one constant false gate elsewhere. -/
def clipF (Cf : Nat -> Nat -> Prod Circ Nat) (M Qb : Nat) (m qd : Nat) : Prod Circ Nat :=
  cond (Nat.blt m M && Nat.blt qd Qb) (nrm (Cf m qd)) ([FmV.cst false], 0)

theorem clip_lt (Cf : Nat -> Nat -> Prod Circ Nat) (M Qb m qd : Nat) : (clipF Cf M Qb m qd).2 < (clipF Cf M Qb m qd).1.length := by
  unfold clipF
  cases Nat.blt m M && Nat.blt qd Qb with
  | true => exact Found.Pnp2732.nrm_lt _
  | false => exact Nat.zero_lt_one

theorem clip_in (Cf : Nat -> Nat -> Prod Circ Nat) (M Qb m qd : Nat) (hm : m < M) (hq : qd < Qb) :
    clipF Cf M Qb m qd = nrm (Cf m qd) := by
  have e1 : Nat.blt m M = true := Nat.ble_eq_true_of_le hm
  have e2 : Nat.blt qd Qb = true := Nat.ble_eq_true_of_le hq
  unfold clipF
  rw [e1, e2]
  rfl

theorem clip_size (e : Found.Pnp3.PE) (n L l M Qb : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M Qb Cf) (SC : Nat) (h1 : 1 ≤ SC)
    (hSC : forall m qd, m < M -> qd < Qb -> Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (m qd : Nat) : sizeC (clipF Cf M Qb m qd).1 ≤ SC := by
  cases Nat.lt_or_ge m M with
  | inr hm =>
    have e1 : Nat.blt m M = false := by
      cases e2 : Nat.blt m M with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e2) hm) (Nat.lt_irrefl m)
    unfold clipF
    rw [e1]
    exact h1
  | inl hm =>
    cases Nat.lt_or_ge qd Qb with
    | inl hq =>
      rw [clip_in Cf M Qb m qd hm hq]
      exact Nat.le_trans (Found.Pnp2732.nrm_size _) (Nat.le_trans (Nat.add_le_add_right (hC m qd hm hq).1 1) (hSC m qd hm hq))
    | inr hq =>
      have e1 : Nat.blt qd Qb = false := by
        cases e2 : Nat.blt qd Qb with
        | false => rfl
        | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e2) hq) (Nat.lt_irrefl qd)
      unfold clipF
      rw [e1, Bool.and_false]
      exact h1

theorem clip_spec (e : Found.Pnp3.PE) (n L l M Qb : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M Qb Cf) (m : Nat) (hm : m < M) (q : Prod (List (List Bool)) (List Bool))
    (hq : (Found.Pnp2679.Qof f q).length < Qb) : Found.Pnp2727.LSpec n L l f (clipF Cf M Qb) m q := by
  intro s t hs ht
  rw [clip_in Cf M Qb m _ hm hq, Found.Pnp2732.nrm_val]
  exact (hC m (Found.Pnp2679.Qof f q).length hm hq).2 q s t rfl hs ht

section
variable (e : Found.Pnp3.PE) (n L l M t0 c hh base : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
  (Cf : Nat -> Nat -> Prod Circ Nat) (hC : Found.Pnp2682.CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf)
  (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
  (y1 : List Bool) (ys : List (List Bool)) (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
include hC hT hyk

/-- **The round circuit computes the rounds.** -/
theorem rounds_circ (x : Nat -> Bool) (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (y0 : List Bool) (C0 : Circ) :
    (Found.Pnp2722.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).2.map
        (Found.Pnp2712.readW x (evalC x (Found.Pnp2722.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).1)) =
      Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys)) t0 [] :=
  Found.Pnp2731.iter_valL n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0
    (fun ps hps hpsk y hy m hm => clip_spec e n L l M _ f Cf hC m hm (ps, y) (Found.Pnp2684.qof_lt n t0 f (ps, y) hpsk hy hps))
    x c y0 hx (fun _ _ _ _ _ _ _ => clip_lt _ _ _ _ _) hT hyk t0 C0 [] [] (fun _ h => nomatch h) (fun _ h => nomatch h) rfl
    (Nat.le_of_eq (Nat.zero_add t0))

/-- **The round circuit is small.** -/
theorem rounds_size (Tb QB SC : Nat) (h1 : 1 ≤ SC)
    (hSC : forall m qd, m < M -> qd < Found.Pnp2684.qlen n t0 + 1 ->
      Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (hTb : forall m, m < M -> (g m).length ≤ Tb)
    (hQB : forall m w, m < M -> w ≤ t0 -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB)
    (C0 : Circ) :
    sizeC (Found.Pnp2722.iterC n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M y1 ys t0 C0 []).1 ≤
      sizeC C0 + t0 * ((ys.length + 1) * (n + 1 + (M * (Tb * (t0 * (3 * 2 ^ (n + 1)) + QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) +
        (M + 1) * (3 * (M + 1)))) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1)) :=
  Found.Pnp2733.iter_sizeB n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base g hh M
    (Tb * (t0 * (3 * 2 ^ (n + 1)) + QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) t0
    (fun W ps y m C1 hW hWb hm => Found.Pnp2725.thr_G n L l f (clipF Cf M (Found.Pnp2684.qlen n t0 + 1)) base W ps y g hh m C1
      t0 Tb QB SC hW hWb (hT m) (hTb m hm) (hQB m W.length hm hWb) (clip_size e n L l M _ f Cf hC SC h1 hSC m _))
    y1 ys hyk t0 C0 [] (fun _ h => nomatch h) (Nat.le_of_eq (Nat.zero_add t0))
end

end Found.Pnp2734

#print axioms Found.Pnp2734.clip_lt
#print axioms Found.Pnp2734.clip_in
#print axioms Found.Pnp2734.clip_size
#print axioms Found.Pnp2734.clip_spec
#print axioms Found.Pnp2734.rounds_circ
#print axioms Found.Pnp2734.rounds_size
