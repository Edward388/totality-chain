/-
  T330 piece 313. found/Pnp313 -- succinct tableau satisfiability is hard (route W, step W4d).

  SSP D: the instances enc (tr L1) x with L1 >= 2 whose succinct tableau instance SSa for the
  decision program D holds. DecP Dss S P z: the register program Dss decides P z within S |z| steps.
  Main result ss_hard: there are a program D (the LX decider of Pnp283) and constants A, B such
  that no register program decides SSP D within S steps where, for all large n,
  redN A B n + S (|enc (tr (B + A n)) x|) <= 2^n. Proof: the instance builder RED A B (Pnp312)
  followed by such a decider would decide LX within 2^n steps on all long inputs (lx_ss, tz_pow),
  against Pnp282.lx_out_large.
    * SSP, DecP, inst_len, ssp_inst, ss_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp312

namespace Found.Pnp313

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp43 (rule)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside frag_runs)
open Found.Owf4 (outBit)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (len_app map_len)
open Found.Pnp282 (DecAt lx_out_large)
open Found.Pnp292 (RD)
open Found.Pnp294 (DC MZ)
open Found.Pnp308 (SSa)
open Found.Pnp309 (kk NN qq lx_ss)
open Found.Pnp312 (RED red_run red_len redN)

/-- The satisfiable succinct tableau instances of the program D. -/
def SSP (D : List Ins) (z : List Bool) : Prop :=
  Exists fun L1 => Exists fun x => z = enc (tr L1) x /\ 2 <= L1 /\
    SSa (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x

/-- Dss decides the proposition P z within S |z| steps. -/
def DecP (Dss : List Ins) (S : Nat -> Nat) (P : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun N => Exists fun y => N <= S z.length /\ Runs Dss N 0 (inpR z) Dss.length y /\
    Inside Dss N (Cfg.mk 0 (inpR z)) /\ (outBit (y 16) = true <-> P z)

theorem ssp_inst (D : List Ins) (L1 : Nat) (x : List Bool) (h2 : 2 <= L1) :
    SSP D (enc (tr L1) x) <-> SSa (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x := by
  apply Iff.intro
  · intro h
    have ⟨L1', x', e, _, hs⟩ := h
    have ⟨e1, e2⟩ := Found.Pnp295.fst_eq e
    have eL : L1 = L1' := Found.Owf298.tr_inj _ _ e1
    rw [eL, e2]
    exact hs
  · intro h
    exact Exists.intro L1 (Exists.intro x (And.intro rfl (And.intro h2 h)))

theorem bool_of_iff (b c : Bool) (h : b = true <-> c = true) : b = c := by
  cases b with
  | false =>
    cases c with
    | false => rfl
    | true => exact h.2 rfl
  | true =>
    cases c with
    | false => exact (h.1 rfl).symm
    | true => rfl

theorem ss_hard : Exists fun D : List Ins => Exists fun A : Nat => Exists fun B : Nat =>
    forall (Dss : List Ins) (S : Nat -> Nat), (forall z, DecP Dss S (SSP D) z) ->
      (Exists fun n0 => forall n, n0 <= n -> redN A B n + S ((B + A * n) + (B + A * n) + 2 + n) <= pow2 n) -> False := by
  have ⟨Fs, cf, hD⟩ := Found.Pnp283.lx_dec
  let D := Found.Pnp283.PX Fs cf
  let a := Found.Pnp310.aZ Fs.length cf
  let b := Found.Pnp310.bZ Fs.length cf
  refine Exists.intro D (Exists.intro a (Exists.intro (a + b + 2) ?_))
  intro Dss S hS hfast
  have ⟨n0, hn0⟩ := hfast
  let D' := RED a (a + b + 2) ++ Dss.map (shift (RED a (a + b + 2)).length)
  have sR : Sub D' 0 (RED a (a + b + 2)) := fun i ins h => by
    rw [Nat.zero_add]; exact Found.Owf129.nthI_app_l _ _ i ins h
  have sD : Sub D' (RED a (a + b + 2)).length (Dss.map (shift (RED a (a + b + 2)).length)) := by
    have h0 : Sub D' 0 D' := fun i ins h => by rw [Nat.zero_add]; exact h
    have h1 := sub_app_r _ _ _ _ h0
    rw [Nat.zero_add] at h1
    exact h1
  have fD := sub_frag _ _ _ sD
  have hlen : D'.length = (RED a (a + b + 2)).length + Dss.length := by
    show (RED a (a + b + 2) ++ Dss.map (shift (RED a (a + b + 2)).length)).length = _
    rw [len_app, map_len]
  apply lx_out_large D' n0
  intro x hx
  let n := x.length
  let L1 := a + b + 2 + a * n
  let z := enc (tr L1) x
  have h2 : 2 <= L1 := Nat.le_trans (Nat.le_add_left 2 (a + b)) (Nat.le_add_right _ _)
  have hT : Found.Pnp294.Tz (Found.Pnp283.pxN Fs cf) n <= pow2 L1 := by
    refine Nat.le_trans (Found.Pnp310.tz_pow Fs cf n) (Found.Pnp64.pow2_mono _ _ ?_)
    show a * (n + 1) + b <= a + b + 2 + a * n
    rw [Nat.mul_succ, Nat.add_comm (a * n) a, Nat.add_assoc a (a * n) b, Nat.add_comm (a * n) b,
      <- Nat.add_assoc a b (a * n)]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  -- the builder, then the decider
  have R1 : Runs D' (redN a (a + b + 2) n) 0 (inpR x) (RED a (a + b + 2)).length (inpR z) := by
    rw [red_len]
    exact red_run D' a (a + b + 2) sR x
  have ⟨N, y, hN, R2, hin, hout⟩ := hS z
  have R2' := frag_runs D' _ Dss fD N _ y R2 hin
  have R := runs_seq D' _ _ _ _ _ _ _ _ R1 R2'
  rw [<- hlen] at R
  have hres := Found.Owf125.res_of_runs D' _ _ x y R (Nat.le_refl _)
  have ⟨N', y', hN', R', hin', hy'⟩ := Found.Owf444.res_runs D' _ x (y 16) hres
  refine Exists.intro N' (Exists.intro y' (And.intro ?_ (And.intro R' (And.intro hin' ?_))))
  · have hz : z.length = L1 + L1 + 2 + n := by
      show (enc (tr L1) x).length = _
      rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
    refine Nat.le_trans hN' (Nat.le_trans (Nat.add_le_add_left hN _) ?_)
    rw [hz]
    exact hn0 n hx
  · rw [hy']
    apply bool_of_iff
    exact hout.trans ((ssp_inst D L1 x h2).trans (lx_ss D _ _ hD x L1 h2 hT).symm)

end Found.Pnp313

#print axioms Found.Pnp313.ssp_inst
#print axioms Found.Pnp313.bool_of_iff
#print axioms Found.Pnp313.ss_hard
