/-
  T330 piece 1080. found/Pnp1080 -- Kannan's theorem for register machines (route (a)-3: for every
  polynomial bound pe e on the encoding length of circuits, some SigK 2 language has no circuits of
  that size. If every NP_RM language has such circuits, the Karp--Lipton collapse of Pnp1077 puts
  the third-level hard language of Pnp1038 at the second level; otherwise some NP_RM language
  lacks them, and NP_RM is inside SigK 2 (np_sig2). The case split is the one classical point: it
  is a hypothesis of kannan_rm2, not a global axiom).
  principle: AXIOM_SOURCES#AS-LEM (the case split is a hypothesis of kannan_rm2 only).

  np_sig2: every NP_RM language is SigK 2 (the verifier read through fET, the second quantifier
  unused). kannan_rm2: Kannan's theorem.
    * np_sig2, kannan_rm2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1077
import found.Pnp1038

namespace Found.Pnp1080

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp914 (SigK)
open Found.Pnp1038 (SmallE)

theorem np_sig2 (L : List Bool -> Bool) (h : InNPrm L) : SigK 2 L :=
  match h with
  | ⟨V, b, ⟨D, e, hD⟩, hL⟩ =>
    Found.Pnp1059.sig2_intro (fun t => V (fET t))
      (Found.Pnp1062.inP_bf _ (Found.Pnp1062.bf_dec V D e hD fET cf_fET)) b (.c 0) L
      (fun x => (hL x).trans ⟨fun ⟨y, hy, hv⟩ => ⟨y, hy, fun z _ => by
          show V (fET (enc (enc x y) z)) = true
          rw [fET_enc]; exact hv⟩,
        fun ⟨y, hy, hall⟩ => ⟨y, hy, by
          have h0 := hall [] (Nat.zero_le _)
          have e0 : V (fET (enc (enc x y) [])) = true := h0
          rw [fET_enc] at e0
          exact e0⟩⟩)

theorem kannan_rm2 (e : PE)
    (lem : (forall L, InNPrm L -> SmallE e L) \/ Exists fun L => InNPrm L /\ (SmallE e L -> False)) :
    Exists fun L => SigK 2 L /\ (SmallE e L -> False) :=
  match lem with
  | Or.inl hS =>
    match Found.Pnp1038.sig3_hard e with
    | ⟨H, h3, hn⟩ => ⟨H, Found.Pnp1077.kl_sig3 e hS H h3, hn⟩
  | Or.inr ⟨L, hL, hn⟩ => ⟨L, np_sig2 L hL, hn⟩

end Found.Pnp1080

#print axioms Found.Pnp1080.np_sig2
#print axioms Found.Pnp1080.kannan_rm2
