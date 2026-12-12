/-
  T330 piece 985. found/Pnp985 -- format and range as one checking stage, with a frame (route
  (a)-2, route R1: Pnp982 again, now carrying the registers outside the ones the three parts use:
  the format stage keeps them by its invariant LInv, the glue by its frame, the range stage by
  Pnp984; so after the range stage T is still in Tr and every other register has its start value).

  FFr i j c t W K Tr x0 y: y agrees with x0 outside i, j, c, t, W, K, Tr. fr_specF: the StageSpec
  of Pnp982 with Post RInv T, T ones in Tr and FFr x0.
    * FFr; fr_specF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp982
import found.Pnp984

namespace Found.Pnp985

open Found.Pnp774 (IIns)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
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

def FFr (i j c t W K Tr : Nat) (x0 y : Nat -> List Bool) : Prop :=
  forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
    Nat.beq r W = false -> Nat.beq r K = false -> Nat.beq r Tr = false -> y r = x0 r

theorem fr_specF (xs : List (List Bool)) (q : List IIns) (o K Dn k i t W a c Bad G Tr k2 j Done E X A B Pp Pq Pj Pr R D : Nat)
    (hF : FmtStageAt q o K Dn k i t W a c Bad G) (DD : Dst i t W a c) (KD : KDst K i t W a c)
    (hG : GlueAt q G i Tr K c) (hR : RStageAt q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hTK : Nat.beq Tr K = false) (hTc : Nat.beq Tr c = false) (hiT : Nat.beq i Tr = false) (htT : Nat.beq t Tr = false)
    (hWT : Nat.beq W Tr = false) (haT : Nat.beq a Tr = false)
    (hjc : Nat.beq j c = false) (hjt : Nat.beq j t = false) (hij : Nat.beq i j = false)
    (hWj : Nat.beq W j = false) (haj : Nat.beq a j = false) (hKj : Nat.beq K j = false)
    (hTj : Nat.beq Tr j = false) (hTt : Nat.beq Tr t = false) (hTW : Nat.beq Tr W = false) (hTi : Nat.beq Tr i = false)
    (w T : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hT0 : x0 Tr = trs T) :
    StageSpec xs q o Done Bad (fun x => LInv i t W a c K w x0 0 x /\ x K = trs T)
      (fun y => RInv i t W a w T y /\ y Tr = trs T /\ FFr i j c t W K Tr x0 y)
      (FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u) := by
  have bs := Found.Pnp831.beq_symm
  have gl : forall y, LInv i t W a c K w x0 T y -> Exists fun N => Exists fun z => IRuns xs q N G y (G + 9) z /\
      RInv i t W a w 0 z /\ z K = trs T /\ z Tr = trs T /\
      (forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false ->
        z r = y r) /\ LInv i t W a c K w x0 T y := fun y hy => by
    have hy0 := hy
    obtain ⟨⟨_, yt, yW, ya, yc⟩, yk⟩ := hy
    have yT : y Tr = trs T := by
      rw [yk Tr (bs i Tr hiT) (bs t Tr htT) (bs W Tr hWT) hTc hTK]
      exact hT0
    obtain ⟨N, z, Rz, hz, zK, zT, _, zk⟩ := glue_run xs q G i t W a Tr K c w T hG hTK hTc (bs c K KD.cK) hiT KD.iK DD.ic
      htT KD.tK DD.tc DD.d3.ti hWT KD.WK DD.Wc DD.d3.Wi haT KD.aK DD.ac DD.ai y yt yW ya yT yc
    exact ⟨N, z, Rz, hz, zK, zT, zk, hy0⟩
  have rs : forall z0, s = encLog w (decL w s) T -> StageSpec xs q (G + 9) Done Bad
      (fun x => RInv i t W a w 0 x /\ x K = trs T /\ RFr i j c t W K z0 x)
      (fun y => RInv i t W a w T y /\ RFr i j c t W K z0 y) (forall u, u < T -> InP (decL w s) P w u) := fun z0 he =>
    range_specF xs q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad hR hjc DD.tc hjt hij DD.ic
      DD.d3.it DD.d3.Wi hWj DD.Wc DD.d3.Wt DD.aW DD.ac haj DD.ai DD.aT (bs i K KD.iK) hKj (bs c K KD.cK) (bs t K KD.tK)
      (bs W K KD.WK) (bs a K KD.aK) w (decL w s) T (by rw [← he]; exact hs) P sP hk2 hPw z0
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1.1 hc.1.2
    obtain ⟨N1, y1, R1, h1⟩ := (Found.Pnp973.fmt_spec xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0).1 x hx hc.1
    obtain ⟨N2, y2, R2, h2, k2, t2, f2, l1⟩ := gl y1 h1
    obtain ⟨N3, y3, R3, h3, f3⟩ := (rs y2 he).1 y2 ⟨h2, k2, fun _ _ _ _ _ _ _ => rfl⟩ hc.2
    refine ⟨_, y3, iruns_seq xs q _ N3 o (G + 9) Done x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3, h3,
      ?_, fun r ri rj rc rt rW rK rT => ?_⟩
    · rw [f3 Tr hTi hTj hTc hTt hTW hTK]; exact t2
    · rw [f3 r ri rj rc rt rW rK, f2 r ri rT rK rc]
      exact l1.2 r ri rt rW rc rK
  · obtain ⟨N1, y1, hr⟩ := fmt_stage xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0 x hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N1, y1, hb⟩
    | inl hf =>
      obtain ⟨R1, h1, he⟩ := hf
      have hc1 : FmtC xs k w T s := ⟨by rw [he]; exact len_encLog w _ T,
        Found.Pnp973.log_recG xs k w (decL w s) T (by rw [← he]; exact hs) (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
      obtain ⟨N2, y2, R2, h2, k2, _, _, _⟩ := gl y1 h1
      obtain ⟨N3, y3, R3⟩ := (rs y2 he).2 y2 ⟨h2, k2, fun _ _ _ _ _ _ _ => rfl⟩ (fun hp => hn ⟨hc1, hp⟩)
      exact ⟨_, y3, iruns_seq xs q _ N3 o (G + 9) Bad x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3⟩

end Found.Pnp985

#print axioms Found.Pnp985.fr_specF
