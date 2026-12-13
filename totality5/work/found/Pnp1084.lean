/-
  T330 piece 1084. found/Pnp1084 -- format, range and the last-record acceptance as one stage
  within a step bound (route (a)-2, route R1, the time count (viii): frl_spec of Pnp993 with the
  bounded stages of Pnp1082 and Pnp1079; registers 30, 33, 34 grow by at most one bit a step
  (Pnp1016), so after the first stage they have at most L + B1 bits when they start with at most
  L bits and the first stage takes at most B1 steps).

  fB1, fB: the bounds. frl_specB: frl_spec as a StageSpecB.
    * fB1, fB, frl_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1082
import found.Pnp1079
import found.Pnp993

namespace Found.Pnp1084

open Found.Pnp774 (IIns binV)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp948 (Dst)
open Found.Pnp951 (KDst LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp985 (FFr)
open Found.Pnp991 (LastAt Fr5)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1037 (cF)
open Found.Pnp1048 (rS)
open Found.Pnp779 (lead)
open Found.Pnp9 (pow2)

def fB1 (P : List IIns) (T w cf J L : Nat) : Nat :=
  Found.Pnp1082.frB T w cf L + (T * (3 * rS P w J + 7 * w + 4 + 2) + 1)

def fB (P : List IIns) (T' w cf J L : Nat) : Nat :=
  fB1 P (T' + 1) w cf J L +
    (Found.Pnp1078.lpB (L + fB1 P (T' + 1) w cf J L) T' w cf + Found.Pnp1076.aB w (T' * (cF w cf + 2) + 1))

theorem frl_specB (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hL : LastAt q Done k H Acc Bad Dl)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hT0 : x0 19 = trs (T' + 1))
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : (T' + 1) * (w + 2) <= Pf)
    (J : Nat) (hTJ : (T' + 1) * (w + 2) <= pow2 J) (hC : (encP P sP).length < pow2 J) (hj0 : (x0 35).length <= rS P w J)
    (L : Nat) :
    StageSpecB xs q o Acc Bad
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L)
      (fun y => y 2 = trs w /\ y 19 = trs (T' + 1) /\ FFr 30 35 33 31 32 34 19 x0 y)
      ((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H)
      (fB P T' w cf J L) := by
  have DD : Dst 30 31 32 2 33 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have KD : KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have S := Found.Pnp1082.fr_specFB xs q o 34 Dn k 30 31 32 2 33 Bad G 19 k2 35 Done E X A B Pp Pq Pj Pr R D hF DD KD hG hR
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl w (T' + 1) s hs P sP hk2 hPw x0 hT0
    Pf cf hIf hTf J hTJ hC hj0 L
  have hT' : T' * (w + 2) <= Pf := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ T')) hTf
  have LS : forall y, (forall u, u < T' + 1 -> InP (decL w s) P w u) -> s = encLog w (decL w s) (T' + 1) ->
      StageSpecB xs q Done Acc Bad
        (fun x => Found.Pnp967.RInv 30 31 32 2 w (T' + 1) x /\ x 19 = trs (T' + 1) /\ Fr5 y x /\
          (x 30).length <= L + fB1 P (T' + 1) w cf J L /\ (x 33).length <= L + fB1 P (T' + 1) w cf J L /\
          (x 34).length <= L + fB1 P (T' + 1) w cf J L) (Fr5 y)
        ((decL w s T').pc = H) _ := fun y hall he =>
    Found.Pnp1079.last_specB Pf cf hIf xs q Done k H Acc Bad Dl hL w (decL w s) T' (by rw [← he]; exact hs)
      (fun u hu => Found.Pnp988.inp_lt _ P w u (hall u hu)) y (L + fB1 P (T' + 1) w cf J L) hT'
  have lenB : forall x N1 y, IRuns xs q N1 o x Done y -> N1 <= fB1 P (T' + 1) w cf J L -> forall r,
      (x r).length <= L -> (y r).length <= L + fB1 P (T' + 1) w cf J L := fun x N1 y R1 b1 r hr =>
    Nat.le_trans (Found.Pnp1016.iruns_len xs q N1 o _ x y R1 r) (Nat.add_le_add hr b1)
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) (T' + 1) := Found.Pnp952.fmt_good xs k w (T' + 1) s hs hc.1.1.1 hc.1.1.2
    obtain ⟨N1, y, b1, R1, hy, yT, yf⟩ := S.1 x ⟨hx.1, hx.2.1, hx.2.2.2⟩ hc.1
    obtain ⟨N2, z, b2, R2, zf⟩ := (LS y hc.1.2 he).1 y ⟨hy.1, yT, fun _ _ _ _ _ _ => rfl,
      lenB x N1 y R1 b1 30 hx.2.1, lenB x N1 y R1 b1 33 hx.2.2.1, lenB x N1 y R1 b1 34 hx.2.2.2⟩ hc.2
    refine ⟨_, z, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Done Acc x y z R1 R2, ?_, ?_,
      fun r r30 r35 r33 r31 r32 r34 r19 => ?_⟩
    · rw [zf 2 rfl rfl rfl rfl rfl]; exact hy.1.2.2.2
    · rw [zf 19 rfl rfl rfl rfl rfl]; exact yT
    · rw [zf r r30 r31 r32 r33 r34]; exact yf r r30 r35 r33 r31 r32 r34 r19
  · cases Found.Pnp996.fmtC_dec xs k w (T' + 1) s hs with
    | inr nf =>
      obtain ⟨N1, y, b1, R1⟩ := S.2 x ⟨hx.1, hx.2.1, hx.2.2.2⟩ (fun c => nf c.1)
      exact ⟨N1, y, Nat.le_trans b1 (Nat.le_add_right _ _), R1⟩
    | inl hc1 =>
      have he : s = encLog w (decL w s) (T' + 1) := Found.Pnp952.fmt_good xs k w (T' + 1) s hs hc1.1 hc1.2
      cases Found.Pnp967.all_or_first (fun u => InP (decL w s) P w u) (Found.Pnp961.inP_dec (decL w s) P w) (T' + 1) with
      | inr hf2 =>
        obtain ⟨t0, ht0, hn0, _⟩ := hf2
        obtain ⟨N1, y, b1, R1⟩ := S.2 x ⟨hx.1, hx.2.1, hx.2.2.2⟩ (fun c => hn0 (c.2 t0 ht0))
        exact ⟨N1, y, Nat.le_trans b1 (Nat.le_add_right _ _), R1⟩
      | inl hall =>
        obtain ⟨N1, y, b1, R1, hy, yT, _⟩ := S.1 x ⟨hx.1, hx.2.1, hx.2.2.2⟩ ⟨hc1, hall⟩
        obtain ⟨N2, z, b2, R2⟩ := (LS y hall he).2 y ⟨hy.1, yT, fun _ _ _ _ _ _ => rfl,
          lenB x N1 y R1 b1 30 hx.2.1, lenB x N1 y R1 b1 33 hx.2.2.1, lenB x N1 y R1 b1 34 hx.2.2.2⟩
          (fun e => hn ⟨⟨hc1, hall⟩, e⟩)
        exact ⟨_, z, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Done Bad x y z R1 R2⟩

end Found.Pnp1084

#print axioms Found.Pnp1084.frl_specB
