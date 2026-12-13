/-
  T330 piece 1155. found/Pnp1155 -- format, glue and range as one checking stage with potential
  bounds (route (a)-2, PNP_MAP note 91 (c): fr_specFB of Pnp1082 with the format stage of Pnp1145
  (fmt_specP, slope cP w) and the range stage of Pnp1150 (range_specPF, slope cOk P w, start
  potential at most Lj, the length of register j); after the glue, register i is zero and register
  c is empty, so the range potential is the length of register j alone; the bound is linear in T
  with a slope that depends on P and w alone).

  frBP: the bound of format and glue. fr_specFP: the stage as a StageSpecB.
    * frBP, fr_specFP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1082
import found.Pnp1145
import found.Pnp1150

namespace Found.Pnp1155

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
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1037 (cF)
open Found.Pnp779 (lead)
open Found.Pnp774 (binV)
open Found.Pnp9 (pow2)

open Found.Pnp1143 (cP)
open Found.Pnp1148 (cOk)
open Found.Pnp819 (ones)
open Found.Pnp1082 (glue_runB)

def frBP (T w cf L : Nat) : Nat :=
  T * (cP w + 2) + cF w cf + 1 + 1 + (L + (T * (cP w + 2) + cF w cf + 1 + 1) + 1 +
    (L + (T * (cP w + 2) + cF w cf + 1 + 1) + 1) + (7 * T + 2))

theorem fr_specFP (xs : List (List Bool)) (q : List IIns) (o K Dn k i t W a c Bad G Tr k2 j Done E X A B Pp Pq Pj Pr R D : Nat)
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
    (Lj : Nat) (hj0 : (x0 j).length <= Lj)
    (L : Nat) :
    StageSpecB xs q o Done Bad (fun x => (LInv i t W a c K w x0 0 x /\ x K = trs T) /\ (x i).length <= L /\ (x K).length <= L)
      (fun y => RInv i t W a w T y /\ y Tr = trs T /\ FFr i j c t W K Tr x0 y)
      (FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u)
      (frBP T w cf L + (T * (cOk P w + 2) + 1 + Lj)) := by
  have bs := Found.Pnp831.beq_symm
  have gl : forall y, LInv i t W a c K w x0 T y -> (y i).length <= L + (T * (cP w + 2) + cF w cf + 1 + 1) ->
      (y K).length <= L + (T * (cP w + 2) + cF w cf + 1 + 1) ->
      Exists fun N => Exists fun z => N <= L + (T * (cP w + 2) + cF w cf + 1 + 1) + 1 + (L + (T * (cP w + 2) + cF w cf + 1 + 1) + 1) + (7 * T + 2) /\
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
      (fun x => ((RInv i t W a w 0 x /\ RFr i j c t W K z0 x) /\ x K = trs T) /\
        18 * ones (x i) + (x j).length + (x c).length <= Lj)
      (fun y => RInv i t W a w T y /\ RFr i j c t W K z0 y) (forall u, u < T -> InP (decL w s) P w u)
      (T * (cOk P w + 2) + 1 + Lj) := fun z0 he =>
    Found.Pnp1150.range_specPF xs q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad hR hjc DD.tc hjt hij DD.ic
      DD.d3.it DD.d3.Wi hWj DD.Wc DD.d3.Wt DD.aW DD.ac haj DD.ai DD.aT (bs i K KD.iK) hKj (bs c K KD.cK) (bs t K KD.tK)
      (bs W K KD.WK) (bs a K KD.aK) w (decL w s) T (by rw [← he]; exact hs) P sP hk2 hPw Lj z0
  have FS := Found.Pnp1145.fmt_specP Pf cf hIf xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0 hTf
  have lenB : forall x N1 y1, IRuns xs q N1 o x G y1 -> N1 <= T * (cP w + 2) + cF w cf + 1 + 1 -> forall r,
      (x r).length <= L -> (y1 r).length <= L + (T * (cP w + 2) + cF w cf + 1 + 1) := fun x N1 y1 R1 b1 r hr =>
    Nat.le_trans (Found.Pnp1016.iruns_len xs q N1 o _ x y1 R1 r) (Nat.add_le_add hr b1)
  have rin : forall y2 y1, LInv i t W a c K w x0 T y1 -> RInv i t W a w 0 y2 -> y2 c = [] ->
      (forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false -> y2 r = y1 r) ->
      18 * ones (y2 i) + (y2 j).length + (y2 c).length <= Lj := fun y2 y1 l1 h2 c2 f2 => by
    have e : 18 * ones (y2 i) + (y2 j).length + (y2 c).length = (y2 j).length := by
      rw [Found.Pnp1145.ones_zero (y2 i) (h2.1.trans (Nat.zero_mul _)), c2]; exact Nat.zero_add _
    rw [e, f2 j (bs i j hij) (bs Tr j hTj) (bs K j hKj) hjc, l1.2 j (bs i j hij) hjt (bs W j hWj) hjc (bs K j hKj)]
    exact hj0
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1.1 hc.1.2
    obtain ⟨N1, y1, b1, R1, h1⟩ := FS.1 x hx.1 hc.1
    obtain ⟨N2, y2, b2, R2, h2, k2, t2, f2, c2, l1⟩ := gl y1 h1 (lenB x N1 y1 R1 b1 i hx.2.1) (lenB x N1 y1 R1 b1 K hx.2.2)
    obtain ⟨N3, y3, b3, R3, h3, f3⟩ := (rs y2 he).1 y2 ⟨⟨⟨h2, fun _ _ _ _ _ _ _ => rfl⟩, k2⟩, rin y2 y1 l1 h2 c2 f2⟩ hc.2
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
      obtain ⟨N3, y3, b3, R3⟩ := (rs y2 he).2 y2 ⟨⟨⟨h2, fun _ _ _ _ _ _ _ => rfl⟩, k2⟩, rin y2 y1 l1 h2 c2 f2⟩ (fun hp => hn ⟨hc1, hp⟩)
      exact ⟨_, y3, Nat.add_le_add (Nat.add_le_add b1 b2) b3, iruns_seq xs q _ N3 o (G + 9) Bad x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3⟩

end Found.Pnp1155

#print axioms Found.Pnp1155.fr_specFP
