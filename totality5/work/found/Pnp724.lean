/-
  T330 piece 724. found/Pnp724 -- two quantifiers collapse to deterministic time when
  nondeterministic time does (route (a)-2, step (viii): the collapse of the PPST argument).

  NTg c t: a verifier decided in time t, certificates of length at most c |x|. S2g c t: a verifier V
  decided in time t on enc (enc x w1) w2, with L x = exists w1 (|w1| <= c |x|), for all w2
  (|w2| <= c |x|). Suppose every language of NTg c' (t + 3) is decided in time u (the collapse
  hypothesis at the scale c', t). If V accepts every too long w2 by itself and c' (|enc x w1|) is at
  least c |x| for the w1 in question, then the complement of the inner universal part is in
  NTg c' (t + 3) (Pnp723.dt_compl), so it is decided in time u; complementing again (u + 3) gives a
  nondeterministic definition of L in NTg c (u + 3) (s2_to_nt). A second use of the collapse
  hypothesis then puts L in deterministic time.
    * NTg, S2g, Mz; bnot_true, s2_to_nt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp723
import found.Pnp76

namespace Found.Pnp724

open Found.Pnp4 (enc)
open Found.Pnp720 (InDT)
open Found.Pnp723 (dt_compl)

def NTg (c t : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => InDT t V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= c x.length /\ V (enc x w) = true

def S2g (c t : Nat -> Nat) (L : List Bool -> Bool) (V : List Bool -> Bool) : Prop :=
  InDT t V /\ forall x, L x = true <-> Exists fun w1 : List Bool => w1.length <= c x.length /\
    forall w2 : List Bool, w2.length <= c x.length -> V (enc (enc x w1) w2) = true

/-- The complement of the universal part: some w2 of length at most c' |z| refutes V. -/
def Mz (c' : Nat -> Nat) (V : List Bool -> Bool) (z : List Bool) : Bool :=
  Found.Pnp76.upTo (fun w2 => !(V (enc z w2))) (c' z.length)

theorem bnot_true (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | true => exact Bool.noConfusion h
  | false => rfl

/-- Under the collapse at scale (c', t + 3), a two-quantifier language is nondeterministic. -/
theorem s2_to_nt (c c' t u : Nat -> Nat) (L V : List Bool -> Bool) (hS : S2g c t L V)
    (hlong : forall x w1 w2, c x.length < w2.length -> V (enc (enc x w1) w2) = true)
    (hc : forall x w1, w1.length <= c x.length -> c x.length <= c' (enc x w1).length)
    (hcol : forall M, NTg c' (fun n => t n + 3) M -> InDT u M) : NTg c (fun n => u n + 3) L := by
  obtain ⟨D, hD⟩ := hS.1
  have hM : NTg c' (fun n => t n + 3) (Mz c' V) := by
    refine ⟨fun z => !(V z), ⟨_, dt_compl D t V hD⟩, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact Found.Pnp76.upTo_true _ _ h
    · obtain ⟨w, hw, hv⟩ := h
      exact Found.Pnp76.upTo_of _ w hv _ hw
  obtain ⟨D2, hD2⟩ := hcol _ hM
  refine ⟨fun z => !(Mz c' V z), ⟨_, dt_compl D2 u (Mz c' V) hD2⟩, fun x => ⟨fun hl => ?_, fun hr => ?_⟩⟩
  · obtain ⟨w1, hw1, hall⟩ := (hS.2 x).mp hl
    refine ⟨w1, hw1, ?_⟩
    show (!(Mz c' V (enc x w1))) = true
    cases e : Mz c' V (enc x w1) with
    | false => rfl
    | true =>
      obtain ⟨w2, hw2, hv⟩ := Found.Pnp76.upTo_true _ _ e
      have hv' := bnot_true _ hv
      cases Nat.lt_or_ge (c x.length) w2.length with
      | inl hl2 => rw [hlong x w1 w2 hl2] at hv'; exact Bool.noConfusion hv'
      | inr hg => rw [hall w2 hg] at hv'; exact Bool.noConfusion hv'
  · obtain ⟨w1, hw1, hm⟩ := hr
    have hm' : Mz c' V (enc x w1) = false := bnot_true _ hm
    refine (hS.2 x).mpr ⟨w1, hw1, fun w2 hw2 => ?_⟩
    cases e : V (enc (enc x w1) w2) with
    | true => rfl
    | false =>
      have q := Found.Pnp76.upTo_of (fun w2 => !(V (enc (enc x w1) w2))) w2 (by show (!(V _)) = true; rw [e]; rfl)
        (c' (enc x w1).length) (Nat.le_trans hw2 (hc x w1 hw1))
      have q' : Mz c' V (enc x w1) = true := q
      rw [hm'] at q'
      exact Bool.noConfusion q'

end Found.Pnp724

#print axioms Found.Pnp724.bnot_true
#print axioms Found.Pnp724.s2_to_nt
