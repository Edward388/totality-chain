/-
  T330 piece 1311. found/Pnp1311 -- linear time on the indexed machine is linear time on the
  short-read machine (route (a)-2, step (viii), PNP_MAP note 91 progress 43: n steps of P on the
  indexed machine are at most 5 n steps of its normalizing translation nP T P on the short-read
  machine, ending in a corresponding configuration (nrun; once P has halted, so has nP T P at 9|P|).
  So a language decided by a program on registers below T (output register 16 < T) within a tot + c
  steps (DLINL) is decided by nP T P on the short-read machine, for every m with every input string at
  most 2^m bits long, within 5 (a tot + c) steps (DLINS, dlin_short)).

  DLINS, ProgT; ihalt, nrun, nok_of, dlin_short.
    * DLINS; nrun, dlin_short.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1310
import found.Pnp1110
import found.Pnp1306
import lib.Semi

namespace Found.Pnp1311

open Found.Pnp20 (Cfg)
open Found.Owf4 (outBit)
open Found.Pnp774 (IIns inthI istep irun)
open Found.Pnp778 (emp)
open Found.Pnp784 (xorB)
open Found.Pnp1109 (tot)
open Found.Pnp1110 (DLINL)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1304 (PlacedAt mnL mn_lt mn_ge)
open Found.Pnp1306 (inth_lt inth_ge)
open Found.Pnp1308 (Nr nadr nBody nP len_ncat placed_ncat)
open Found.Pnp1309 (IRW irw_seq)
open Found.Pnp1310 (NCorr NOk nstep)

/-- Every instruction of P uses registers below T. -/
def ProgT (T : Nat) (P : List IIns) : Prop := forall n ins, inthI P n = some ins -> NOk T ins

/-- Linear time on the short-read machine, for every m that bounds the input strings by 2^m. -/
def DLINS (L : List (List Bool) -> Bool) : Prop :=
  Exists fun q : List IIns => Exists fun a : Nat => Exists fun c : Nat => Exists fun s : Bool =>
    forall (xs : List (List Bool)) (m : Nat), (forall x, x ∈ xs -> x.length <= pw 2 m) ->
      Exists fun N => N <= a * tot xs + c /\ q.length <= (irunW m xs q N (Cfg.mk 0 emp)).pc /\
        xorB s (outBit ((irunW m xs q N (Cfg.mk 0 emp)).regs 16)) = L xs

theorem ihalt (xs : List (List Bool)) (P : List IIns) (c : Cfg) (h : inthI P c.pc = none) :
    forall n, irun xs P n c = c
  | 0 => rfl
  | n + 1 => by
    have e : istep xs P c = c := by show Found.Pnp774.iexec xs c (inthI P c.pc) = c; rw [h]; rfl
    show irun xs P n (istep xs P c) = c
    rw [e]; exact ihalt xs P c h n

theorem e5 (n N1 N2 : Nat) (h1 : N1 <= 5) (h2 : N2 <= 5 * n) : N1 + N2 <= 5 * (n + 1) := by
  rw [Nat.mul_succ, Nat.add_comm (5 * n) 5]; exact Nat.add_le_add h1 h2

/-- n indexed steps of P are at most 5 n short-read steps of its normalizing translation. -/
theorem nrun (m : Nat) (xs : List (List Bool)) (hx : forall x, x ∈ xs -> x.length <= pw 2 m)
    (T : Nat) (P : List IIns) (hok : ProgT T P) :
    forall (n : Nat) (c d : Cfg), NCorr T P.length c d ->
      Exists fun N => Exists fun d' : Cfg => N <= 5 * n /\ IRW m xs (nP T P) N d.pc d.regs d'.pc d'.regs /\
        NCorr T P.length (irun xs P n c) d' := by
  have hQ : forall n ins, inthI P n = some ins -> PlacedAt (nP T P) (9 * n) (nBody T P.length n ins) :=
    fun n ins h => by
      have q := placed_ncat T P.length P 0 n ins h
      rw [Nat.zero_add] at q; exact q
  intro n
  induction n with
  | zero => intro c d hc; exact ⟨0, d, Nat.le_refl 0, ⟨rfl, fun _ => rfl⟩, hc⟩
  | succ n ih =>
    intro c d hc
    cases Nat.lt_or_ge c.pc P.length with
    | inl hlt =>
      obtain ⟨ins, hins⟩ := inth_lt P c.pc hlt
      obtain ⟨N1, d1, h1, R1, hc1⟩ := nstep m xs hx (nP T P) T P.length P hQ c d ins hins hlt (hok c.pc ins hins) hc
      obtain ⟨N2, d2, h2, R2, hc2⟩ := ih (istep xs P c) d1 hc1
      exact ⟨N1 + N2, d2, e5 n N1 N2 h1 h2, irw_seq m xs (nP T P) N1 N2 _ _ _ _ _ _ R1 R2, hc2⟩
    | inr hge =>
      have hh : irun xs P (n + 1) c = c := ihalt xs P c (inth_ge P c.pc hge) (n + 1)
      rw [hh]
      exact ⟨0, d, Nat.zero_le _, ⟨rfl, fun _ => rfl⟩, hc⟩

theorem e5m (a t c N : Nat) (h : N <= a * t + c) : 5 * N <= 5 * a * t + 5 * c := by
  have e : 5 * a * t + 5 * c = 5 * (a * t + c) := by lib_nat
  rw [e]; exact Nat.mul_le_mul_left 5 h

/-- A program on registers below T deciding L in linear time decides it on the short-read machine. -/
theorem dlin_short (L : List (List Bool) -> Bool) (p : List IIns) (a c : Nat) (s : Bool) (T : Nat)
    (hT : 16 < T) (hok : ProgT T p)
    (hp : forall xs : List (List Bool), Exists fun N => N <= a * tot xs + c /\
      p.length <= (irun xs p N (Cfg.mk 0 emp)).pc /\
      xorB s (outBit ((irun xs p N (Cfg.mk 0 emp)).regs 16)) = L xs) : DLINS L := by
  refine ⟨nP T p, 5 * a, 5 * c, s, fun xs m hx => ?_⟩
  obtain ⟨N, hN, hpc, hout⟩ := hp xs
  have h0 : NCorr T p.length (Cfg.mk 0 emp) (Cfg.mk 0 emp) := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨N', d', hN', R, hc⟩ := nrun m xs hx T p hok N _ _ h0
  have hlen : (nP T p).length = 9 * p.length := len_ncat T p.length 0 p
  have hpc' : d'.pc = 9 * p.length := by rw [hc.pc]; show 9 * mnL _ p.length = _; rw [mn_ge _ p.length hpc]
  refine ⟨N', Nat.le_trans hN' (e5m a (tot xs) c N hN), ?_, ?_⟩
  · rw [R.1, hpc', hlen]; exact Nat.le_refl _
  · rw [R.2 16, hc.lo 16 hT]; exact hout

/-- The register bound of a DLINL program, given. -/
theorem dlinL_short (L : List (List Bool) -> Bool)
    (h : Exists fun p : List IIns => Exists fun a : Nat => Exists fun c : Nat => Exists fun s : Bool =>
      Exists fun T : Nat => 16 < T /\ ProgT T p /\
      forall xs : List (List Bool), Exists fun N => N <= a * tot xs + c /\
        p.length <= (irun xs p N (Cfg.mk 0 emp)).pc /\
        xorB s (outBit ((irun xs p N (Cfg.mk 0 emp)).regs 16)) = L xs) : DLINS L :=
  match h with
  | ⟨p, a, c, s, T, hT, hok, hp⟩ => dlin_short L p a c s T hT hok hp

end Found.Pnp1311

#print axioms Found.Pnp1311.ihalt
#print axioms Found.Pnp1311.e5
#print axioms Found.Pnp1311.nrun
#print axioms Found.Pnp1311.e5m
#print axioms Found.Pnp1311.dlin_short
#print axioms Found.Pnp1311.dlinL_short
