/-
  T330 piece 1082. found/Pnp1082 -- format, glue and range as one checking stage within a step
  bound (route (a)-2, route R1, the time count (viii): Pnp985 again with the bounded stages: the
  format stage of Pnp1043, the glue (two clears and a copy of T ones, at most
  (L' + 1) + (L' + 1) + (7 T + 2) steps where L' bounds registers i and K after the format stage,
  which grow by at most one bit a step, Pnp1016), and the range stage with its frame (Pnp1081);
  the format condition is decided (Pnp996) to bound the rejecting runs).

  glue_runB: glue_run with the bound. frB: the bound of format and glue. fr_specFB: fr_specF as a
  StageSpecB.
    * glue_runB, frB, fr_specFB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp985
import found.Pnp1081
import found.Pnp1043
import found.Pnp996

namespace Found.Pnp1082

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp967 (RInv)

open Found.Pnp774 (IIns)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp948 (Dst)
open Found.Pnp951 (KDst LInv)
open Found.Pnp957 (FmtStageAt decL fmt_stage)
open Found.Pnp961 (InP)
open Found.Pnp967 (RInv RStageAt)
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt glue_run)
open Found.Pnp984 (RFr range_specF)
open Found.Pnp985 (FFr)
open Found.Pnp984 (RFr)
open Found.Pnp1048 (rS RInvB)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1037 (cF)
open Found.Pnp779 (lead)
open Found.Pnp774 (binV)
open Found.Pnp9 (pow2)

def frB (T w cf L : Nat) : Nat :=
  T * (cF w cf + 2) + 1 + 1 + (L + (T * (cF w cf + 2) + 1 + 1) + 1 + (L + (T * (cF w cf + 2) + 1 + 1) + 1) + (7 * T + 2))

theorem glue_runB (xs : List (List Bool)) (q : List IIns) (o i t W a Tr K c w T : Nat) (h : GlueAt q o i Tr K c)
    (hTK : Nat.beq Tr K = false) (hTc : Nat.beq Tr c = false) (hKc : Nat.beq K c = false)
    (hiT : Nat.beq i Tr = false) (hiK : Nat.beq i K = false) (hic : Nat.beq i c = false)
    (htT : Nat.beq t Tr = false) (htK : Nat.beq t K = false) (htc : Nat.beq t c = false) (hti : Nat.beq t i = false)
    (hWT : Nat.beq W Tr = false) (hWK : Nat.beq W K = false) (hWc : Nat.beq W c = false) (hWi : Nat.beq W i = false)
    (haT : Nat.beq a Tr = false) (haK : Nat.beq a K = false) (hac : Nat.beq a c = false) (hai : Nat.beq a i = false)
    (x : Nat -> List Bool) (ht : x t = []) (hW : x W = []) (ha : x a = trs w) (hT : x Tr = trs T)
    (hc : x c = []) (L : Nat) (li : (x i).length <= L) (lK : (x K).length <= L) :
    Exists fun N => Exists fun y => N <= L + 1 + (L + 1) + (7 * T + 2) /\ IRuns xs q N o x (o + 9) y /\ RInv i t W a w 0 y /\ y K = trs T /\
      y Tr = trs T /\ y c = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨y0, R0, i0, k0⟩ := clr_run xs q o i (o + 1) h.ci (x i) x rfl
  obtain ⟨y1, R1, K1, k1⟩ := clr_run xs q (o + 1) K (o + 2) h.ck (y0 K) y0 rfl
  obtain ⟨y2, R2, T2, K2, c2, k2⟩ := dup_run xs q (o + 2) Tr K c h.du hTK hTc hKc T y1
    (by rw [k1 Tr hTK, k0 Tr (beq_symm i Tr hiT)]; exact hT)
    (by rw [k1 c (beq_symm K c hKc), k0 c (beq_symm i c hic)]; exact hc)
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R2
  have yK : y0 K = x K := k0 K (beq_symm i K hiK)
  refine ⟨_, y2, by rw [yK]; exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right li 1) (Nat.add_le_add_right lK 1)) _,
    iruns_seq xs q _ _ o (o + 2) (o + 9) x y1 y2 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y0 y1 R0 R1) R2,
    ⟨?_, ?_, ?_, ?_⟩, ?_, T2, c2, fun r ri rT rK rc => ?_⟩
  · rw [k2 i hiT hiK hic, k1 i hiK, i0, Nat.zero_mul]; rfl
  · rw [k2 t htT htK htc, k1 t htK, k0 t hti]; exact ht
  · rw [k2 W hWT hWK hWc, k1 W hWK, k0 W hWi]; exact hW
  · rw [k2 a haT haK hac, k1 a haK, k0 a hai]; exact ha
  · rw [K2, K1]; exact Found.Pnp785.app_nil' _
  · rw [k2 r rT rK rc, k1 r rK, k0 r ri]

theorem fr_specFB (xs : List (List Bool)) (q : List IIns) (o K Dn k i t W a c Bad G Tr k2 j Done E X A B Pp Pq Pj Pr R D : Nat)
    (hF : FmtStageAt q o K Dn k i t W a c Bad G) (DD : Dst i t W a c) (KD : KDst K i t W a c)
    (hG : GlueAt q G i Tr K c) (hR : RStageAt q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hTK : Nat.beq Tr K = false) (hTc : Nat.beq Tr c = false) (hiT : Nat.beq i Tr = false) (htT : Nat.beq t Tr = false)
    (hWT : Nat.beq W Tr = false) (haT : Nat.beq a Tr = false)
    (hjc : Nat.beq j c = false) (hjt : Nat.beq j t = false) (hij : Nat.beq i j = false)
    (hWj : Nat.beq W j = false) (haj : Nat.beq a j = false) (hKj : Nat.beq K j = false)
    (hTj : Nat.beq Tr j = false) (hTt : Nat.beq Tr t = false) (hTW : Nat.beq Tr W = false) (hTi : Nat.beq Tr i = false)
    (w T : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hT0 : x0 Tr = trs T)
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : T * (w + 2) <= Pf)
    (J : Nat) (hTJ : T * (w + 2) <= pow2 J) (hC : (encP P sP).length < pow2 J) (hj0 : (x0 j).length <= rS P w J)
    (L : Nat) :
    StageSpecB xs q o Done Bad (fun x => (LInv i t W a c K w x0 0 x /\ x K = trs T) /\ (x i).length <= L /\ (x K).length <= L)
      (fun y => RInvB i t W a j c w (rS P w J) T y /\ y Tr = trs T /\ FFr i j c t W K Tr x0 y)
      (FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u)
      (frB T w cf L + (T * (3 * rS P w J + 7 * w + 4 + 2) + 1)) := by
  have bs := Found.Pnp831.beq_symm
  have gl : forall y, LInv i t W a c K w x0 T y -> (y i).length <= L + (T * (cF w cf + 2) + 1 + 1) ->
      (y K).length <= L + (T * (cF w cf + 2) + 1 + 1) ->
      Exists fun N => Exists fun z => N <= L + (T * (cF w cf + 2) + 1 + 1) + 1 + (L + (T * (cF w cf + 2) + 1 + 1) + 1) + (7 * T + 2) /\
      IRuns xs q N G y (G + 9) z /\
      RInv i t W a w 0 z /\ z K = trs T /\ z Tr = trs T /\
      (forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false ->
        z r = y r) /\ z c = [] /\ LInv i t W a c K w x0 T y := fun y hy li lK => by
    have hy0 := hy
    obtain ⟨⟨_, yt, yW, ya, yc⟩, yk⟩ := hy
    have yT : y Tr = trs T := by
      rw [yk Tr (bs i Tr hiT) (bs t Tr htT) (bs W Tr hWT) hTc hTK]
      exact hT0
    obtain ⟨N, z, bz, Rz, hz, zK, zT, zc, zk⟩ := glue_runB xs q G i t W a Tr K c w T hG hTK hTc (bs c K KD.cK) hiT KD.iK DD.ic
      htT KD.tK DD.tc DD.d3.ti hWT KD.WK DD.Wc DD.d3.Wi haT KD.aK DD.ac DD.ai y yt yW ya yT yc _ li lK
    exact ⟨N, z, bz, Rz, hz, zK, zT, zk, zc, hy0⟩
  have rs : forall z0, s = encLog w (decL w s) T -> StageSpecB xs q (G + 9) Done Bad
      (fun x => (RInvB i t W a j c w (rS P w J) 0 x /\ RFr i j c t W K z0 x) /\ x K = trs T)
      (fun y => RInvB i t W a j c w (rS P w J) T y /\ RFr i j c t W K z0 y) (forall u, u < T -> InP (decL w s) P w u)
      (T * (3 * rS P w J + 7 * w + 4 + 2) + 1) := fun z0 he =>
    Found.Pnp1081.range_specBF xs q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad hR hjc DD.tc hjt hij DD.ic
      DD.d3.it DD.d3.Wi hWj DD.Wc DD.d3.Wt DD.aW DD.ac haj DD.ai DD.aT (bs i K KD.iK) hKj (bs c K KD.cK) (bs t K KD.tK)
      (bs W K KD.WK) (bs a K KD.aK) w (decL w s) T (by rw [← he]; exact hs) P sP hk2 hPw J hTJ hC z0
  have FS := Found.Pnp1043.fmt_specB Pf cf hIf xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0 hTf
  have lenB : forall x N1 y1, IRuns xs q N1 o x G y1 -> N1 <= T * (cF w cf + 2) + 1 + 1 -> forall r,
      (x r).length <= L -> (y1 r).length <= L + (T * (cF w cf + 2) + 1 + 1) := fun x N1 y1 R1 b1 r hr =>
    Nat.le_trans (Found.Pnp1016.iruns_len xs q N1 o _ x y1 R1 r) (Nat.add_le_add hr b1)
  have rin : forall y2 y1, LInv i t W a c K w x0 T y1 -> RInv i t W a w 0 y2 -> y2 c = [] ->
      (forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false -> y2 r = y1 r) ->
      RInvB i t W a j c w (rS P w J) 0 y2 := fun y2 y1 l1 h2 c2 f2 => by
    refine ⟨h2, ?_, by rw [c2]; exact Nat.zero_le _⟩
    rw [f2 j (bs i j hij) (bs Tr j hTj) (bs K j hKj) hjc, l1.2 j (bs i j hij) hjt (bs W j hWj) hjc (bs K j hKj)]
    exact hj0
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1.1 hc.1.2
    obtain ⟨N1, y1, b1, R1, h1⟩ := FS.1 x hx.1 hc.1
    obtain ⟨N2, y2, b2, R2, h2, k2, t2, f2, c2, l1⟩ := gl y1 h1 (lenB x N1 y1 R1 b1 i hx.2.1) (lenB x N1 y1 R1 b1 K hx.2.2)
    obtain ⟨N3, y3, b3, R3, h3, f3⟩ := (rs y2 he).1 y2 ⟨⟨rin y2 y1 l1 h2 c2 f2, fun _ _ _ _ _ _ _ => rfl⟩, k2⟩ hc.2
    refine ⟨_, y3, Nat.add_le_add (Nat.add_le_add b1 b2) b3, iruns_seq xs q _ N3 o (G + 9) Done x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3, h3,
      ?_, fun r ri rj rc rt rW rK rT => ?_⟩
    · rw [f3 Tr hTi hTj hTc hTt hTW hTK]; exact t2
    · rw [f3 r ri rj rc rt rW rK, f2 r ri rT rK rc]
      exact l1.2 r ri rt rW rc rK
  · cases Found.Pnp996.fmtC_dec xs k w T s hs with
    | inr nf =>
      obtain ⟨N1, y1, b1, R1⟩ := FS.2 x hx.1 nf
      exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), R1⟩
    | inl hc1 =>
      have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc1.1 hc1.2
      obtain ⟨N1, y1, b1, R1, h1⟩ := FS.1 x hx.1 hc1
      obtain ⟨N2, y2, b2, R2, h2, k2, _, f2, c2, l1⟩ := gl y1 h1 (lenB x N1 y1 R1 b1 i hx.2.1) (lenB x N1 y1 R1 b1 K hx.2.2)
      obtain ⟨N3, y3, b3, R3⟩ := (rs y2 he).2 y2 ⟨⟨rin y2 y1 l1 h2 c2 f2, fun _ _ _ _ _ _ _ => rfl⟩, k2⟩ (fun hp => hn ⟨hc1, hp⟩)
      exact ⟨_, y3, Nat.add_le_add (Nat.add_le_add b1 b2) b3, iruns_seq xs q _ N3 o (G + 9) Bad x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3⟩

end Found.Pnp1082

#print axioms Found.Pnp1082.glue_runB
#print axioms Found.Pnp1082.fr_specFB
