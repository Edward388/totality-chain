/-
  T330 piece 982. found/Pnp982 -- format and range as one checking stage (route (a)-2, route R1:
  the format stage (Pnp973), the glue (Pnp981) and the range stage (Pnp975) in a row; from the
  start state the run reaches the end of the range stage exactly when the certificate string has T
  good records and every decoded record is at a place of the program, and Bad otherwise).

  fr_spec: with the format stage at o exiting to G, the glue at G and the range stage at G + 9,
  this is a StageSpec from LInv x0 0 with T ones in K (and T ones kept in Tr) to RInv T, with
  condition FmtC s and InP of the decoded log at every record below T.
    * fr_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp973
import found.Pnp975
import found.Pnp981

namespace Found.Pnp982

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
open Found.Pnp973 (FmtC log_recG dec_pc_le)
open Found.Pnp981 (GlueAt glue_run)

theorem fr_spec (xs : List (List Bool)) (q : List IIns) (o K Dn k i t W a c Bad G Tr k2 j Done E X A B Pp Pq Pj Pr R D : Nat)
    (hF : FmtStageAt q o K Dn k i t W a c Bad G) (DD : Dst i t W a c) (KD : KDst K i t W a c)
    (hG : GlueAt q G i Tr K c) (hR : RStageAt q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hTK : Nat.beq Tr K = false) (hTc : Nat.beq Tr c = false) (hiT : Nat.beq i Tr = false) (htT : Nat.beq t Tr = false)
    (hWT : Nat.beq W Tr = false) (haT : Nat.beq a Tr = false)
    (hjc : Nat.beq j c = false) (hjt : Nat.beq j t = false) (hij : Nat.beq i j = false)
    (hWj : Nat.beq W j = false) (haj : Nat.beq a j = false) (hKj : Nat.beq K j = false)
    (w T : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hT0 : x0 Tr = trs T) :
    StageSpec xs q o Done Bad (fun x => LInv i t W a c K w x0 0 x /\ x K = trs T) (RInv i t W a w T)
      (FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u) := by
  have bs := Found.Pnp831.beq_symm
  have gl : forall y, LInv i t W a c K w x0 T y -> Exists fun N => Exists fun z => IRuns xs q N G y (G + 9) z /\
      RInv i t W a w 0 z /\ z K = trs T := fun y hy => by
    obtain ⟨⟨_, yt, yW, ya, yc⟩, yk⟩ := hy
    have yT : y Tr = trs T := by
      rw [yk Tr (bs i Tr hiT) (bs t Tr htT) (bs W Tr hWT) hTc hTK]
      exact hT0
    obtain ⟨N, z, Rz, hz, zK, _, _, _⟩ := glue_run xs q G i t W a Tr K c w T hG hTK hTc (bs c K KD.cK) hiT KD.iK DD.ic
      htT KD.tK DD.tc DD.d3.ti hWT KD.WK DD.Wc DD.d3.Wi haT KD.aK DD.ac DD.ai y yt yW ya yT yc
    exact ⟨N, z, Rz, hz, zK⟩
  have rs : s = encLog w (decL w s) T -> StageSpec xs q (G + 9) Done Bad (fun x => RInv i t W a w 0 x /\ x K = trs T)
      (RInv i t W a w T) (forall u, u < T -> InP (decL w s) P w u) := fun he =>
    Found.Pnp975.range_spec xs q (G + 9) K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad hR hjc DD.tc hjt hij DD.ic
      DD.d3.it DD.d3.Wi hWj DD.Wc DD.d3.Wt DD.aW DD.ac haj DD.ai DD.aT (bs i K KD.iK) hKj (bs c K KD.cK) (bs t K KD.tK)
      (bs W K KD.WK) (bs a K KD.aK) w (decL w s) T (by rw [← he]; exact hs) P sP hk2 hPw
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1.1 hc.1.2
    obtain ⟨N1, y1, R1, h1⟩ := (Found.Pnp973.fmt_spec xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0).1 x hx hc.1
    obtain ⟨N2, y2, R2, h2⟩ := gl y1 h1
    obtain ⟨N3, y3, R3, h3⟩ := (rs he).1 y2 h2 hc.2
    exact ⟨_, y3, iruns_seq xs q _ N3 o (G + 9) Done x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3, h3⟩
  · obtain ⟨N1, y1, hr⟩ := fmt_stage xs q o K Dn k i t W a c Bad G w T hF DD KD s hs x0 x hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N1, y1, hb⟩
    | inl hf =>
      obtain ⟨R1, h1, he⟩ := hf
      have hc1 : FmtC xs k w T s := ⟨by rw [he]; exact len_encLog w _ T,
        Found.Pnp973.log_recG xs k w (decL w s) T (by rw [← he]; exact hs) (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
      obtain ⟨N2, y2, R2, h2⟩ := gl y1 h1
      obtain ⟨N3, y3, R3⟩ := (rs he).2 y2 h2 (fun hp => hn ⟨hc1, hp⟩)
      exact ⟨_, y3, iruns_seq xs q _ N3 o (G + 9) Bad x y2 y3 (iruns_seq xs q N1 N2 o G (G + 9) x y1 y2 R1 R2) R3⟩

end Found.Pnp982

#print axioms Found.Pnp982.fr_spec
