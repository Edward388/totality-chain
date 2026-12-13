/-
  T330 piece 1059. found/Pnp1059 -- the second and third levels in quantifier form (route (a)-3,
  toward the Karp--Lipton collapse on the register machine: SigK 3 is unfolded into
  "exists y1, for all y2, exists y3" over a P_RM check, and a language given by
  "exists y, for all z" over a P_RM check is put at the second level SigK 2 (the middle level is
  the bounded search exB of Pnp977)).

  bool_t, bool_f: Boolean case facts. sig2_intro: an exists-forall form over W in P_RM gives SigK 2.
  sig3_elim: SigK 3 gives an exists-forall-exists form over some V3 in P_RM.
    * bool_t, bool_f, sig2_intro, sig3_elim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp914
import found.Pnp977

namespace Found.Pnp1059

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm)
open Found.Pnp914 (SigK)
open Found.Pnp977 (exB exB_iff)

theorem bool_t (b : Bool) (h : ((!b) = true) -> False) : b = true := by
  cases b with
  | false => exact absurd rfl h
  | true => rfl

theorem bool_f (b : Bool) (h : (b = true) -> False) : (!b) = true := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem sig2_intro (W : List Bool -> Bool) (hW : InPrm W) (b c : PE) (L : List Bool -> Bool)
    (h : forall x, L x = true <-> Exists fun y : List Bool => y.length <= pe b x.length /\
      forall z : List Bool, z.length <= pe c (enc x y).length -> W (enc (enc x y) z) = true) : SigK 2 L := by
  refine ⟨fun w => exB (pe c w.length) (fun z => !(W (enc w z))), b, ?_, fun x => (h x).trans ?_⟩
  · exact ⟨W, c, hW, fun w => exB_iff _ _⟩
  · refine ⟨fun ⟨y, hy, hz⟩ => ⟨y, hy, bool_f _ (fun hv => ?_)⟩, fun ⟨y, hy, hv⟩ => ⟨y, hy, fun z hz => ?_⟩⟩
    · obtain ⟨z, hz', hw⟩ := (exB_iff _ _).1 hv
      rw [hz z hz'] at hw
      exact Bool.noConfusion hw
    · refine bool_t _ (fun hw => ?_)
      have e : exB (pe c (enc x y).length) (fun z => !(W (enc (enc x y) z))) = true := (exB_iff _ _).2 ⟨z, hz, hw⟩
      have hv' : (!(exB (pe c (enc x y).length) (fun z => !(W (enc (enc x y) z))))) = true := hv
      rw [e] at hv'
      exact Bool.noConfusion hv'

theorem sig3_elim (L : List Bool -> Bool) (h : SigK 3 L) :
    Exists fun V3 : List Bool -> Bool => Exists fun b1 : PE => Exists fun b2 : PE => Exists fun b3 : PE =>
      InPrm V3 /\ forall x, L x = true <-> Exists fun y1 : List Bool => y1.length <= pe b1 x.length /\
        forall y2 : List Bool, y2.length <= pe b2 (enc x y1).length ->
          Exists fun y3 : List Bool => y3.length <= pe b3 (enc (enc x y1) y2).length /\
            V3 (enc (enc (enc x y1) y2) y3) = false := by
  obtain ⟨V1, b1, ⟨V2, b2, ⟨V3, b3, hV3, h2⟩, h1⟩, h0⟩ := h
  refine ⟨V3, b1, b2, b3, hV3, fun x => (h0 x).trans ⟨fun ⟨y1, hy1, hv⟩ => ⟨y1, hy1, fun y2 hy2 => ?_⟩,
    fun ⟨y1, hy1, hall⟩ => ⟨y1, hy1, bool_f _ (fun hv => ?_)⟩⟩⟩
  · have hv2 : V2 (enc (enc x y1) y2) = true := bool_t _ (fun hn => by
      have e : V1 (enc x y1) = true := (h1 _).2 ⟨y2, hy2, hn⟩
      rw [e] at hv
      exact Bool.noConfusion hv)
    obtain ⟨y3, hy3, hn3⟩ := (h2 _).1 hv2
    refine ⟨y3, hy3, ?_⟩
    cases e : V3 (enc (enc (enc x y1) y2) y3) with
    | false => rfl
    | true => rw [e] at hn3; exact Bool.noConfusion hn3
  · obtain ⟨y2, hy2, hn2⟩ := (h1 _).1 hv
    obtain ⟨y3, hy3, hf⟩ := hall y2 hy2
    have e : V2 (enc (enc x y1) y2) = true := (h2 _).2 ⟨y3, hy3, by rw [hf]; rfl⟩
    rw [e] at hn2
    exact Bool.noConfusion hn2

end Found.Pnp1059

#print axioms Found.Pnp1059.bool_t
#print axioms Found.Pnp1059.bool_f
#print axioms Found.Pnp1059.sig2_intro
#print axioms Found.Pnp1059.sig3_elim
