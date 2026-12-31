import WmDimension
import WmUniform

noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- A linear obstruction interval is available on every prescribed relative
    prefix, inside the same class as the finite reader. -/
theorem family_intervals (n : ℕ) (hn : 1≤n) :
    ∃ E A : ℕ, 0 < E ∧ ∀ (s : Demands), (∀ u∈s, Conforming n u.2) →
      ∀ m ≥ threshold n s, ∃ d₀ b₀ : ℕ, ∀ k : ℕ, ∀ b ≥ b₀+k*A,
      ∀ d ≥ d₀+k*E+(b-(b₀+k*A))*6, 0 < b ∧ ∃ Q : Body,
      Reader.Family Q ∧ Realizes Q d b ∧ ∀ u∈s, ∀ i : ℕ, i≤k →
        ∃ (P : Body) (a : ℕ), Reader.Family P ∧ Realizes P d a ∧
        0 < a ∧ (a:ℤ)-b = u.1+i ∧ Joint.Shared P Q ∧
        agree n (grades P * inv (grades Q)) (1+C (q^m)*u.2) ∧
        agree n (grades P) (grades Q * targetSeries m u.2) ∧
        agree (n+1) (Growth.series true P) (Growth.series true Q * targetSeries m u.2) ∧
        ∀ r j, 0 < r → r≤n →
         (Module.finrank ℝ (old P r j) : ℤ) - Module.finrank ℝ (old Q r j) =
         (q^m * cf r (grades Q * u.2)).coeff j :=
  uniform_intervals Reader.membership n hn

/-- In dimension d the same closed rows 0..n, open rows 0..n+1, ordinary
    polynomial and all generators hide at least 1 + floor((d-d₀)/E)
    obstruction values. The very same bodies are distinguishable by 2d. -/
theorem linear_ambiguity (n : ℕ) (hn : 1≤n) :
   ∃ E d₀ : ℕ, 0 < E ∧ ∀ d≥d₀, ∃ (Q : Body) (b : ℕ), Reader.Family Q ∧ Realizes Q d b ∧
      0 < b ∧ ∀ i : ℕ, 1 ≤ i → i ≤ (d-d₀)/E →
        ∃ P : Body, Reader.Family P ∧ Realizes P d (b+i) ∧ Joint.Shared P Q ∧
          (∀ r, r≤n → row P r = row Q r) ∧
          (∀ r, r≤n+1 → cf r (Growth.series true P)=cf r (Growth.series true Q)) ∧
          (∀ r j, 0 < r → r≤n →
            Module.finrank ℝ (old P r j) = Module.finrank ℝ (old Q r j)) ∧
          ∃ r, n < r ∧ r≤2*d ∧ (row P r).eval 2 ≠ (row Q r).eval 2 := by
  obtain ⟨E,A,hE,wide⟩ := family_intervals n hn
  let s : Demands := {(0,0)}
  have hc : ∀ u∈s, Conforming n u.2 := by
    intro u hu
    simp only [s,mem_singleton] at hu
    subst u
    simp [Conforming]
  obtain ⟨d₀,b₀,g⟩ := wide s hc _ le_rfl
  refine ⟨E,d₀,hE,?_⟩
  intro d hd
  let k := (d-d₀)/E
  let b := b₀+k*A
  have he : d₀+k*E+(b-(b₀+k*A))*6 ≤ d := by
    have hh : k*E ≤ d-d₀ := Nat.div_mul_le_self _ _
    unfold b
    omega
  obtain ⟨hb,Q,fq,hq,all⟩ := g k b le_rfl d he
  refine ⟨Q,b,fq,hq,hb,?_⟩
  intro i hi hk
  obtain ⟨P,a,fp,hp,_,eq,hs,_,hclosed,hopen,hprod⟩ := all (0,0) (mem_singleton_self _) i hk
  change (a:ℤ)-b=0+i at eq
  rw [show a=b+i by omega] at hp
  have e : ∀ r, r≤n → row P r = row Q r := by
    intro r hr
    simpa [targetSeries,row,cf] using hclosed r hr
  refine ⟨P,fp,hp,hs,e,?_,?_,?_⟩
  · intro r hr
    simpa [targetSeries] using hopen r hr
  · intro r j hr hu
    have h := hprod r j hr hu
    simp only [mul_zero, map_zero, Polynomial.coeff_zero] at h
    omega
  obtain ⟨r,_,hr,hdiff⟩ := Reader.distinguish fp fq hp.2.2.1 hq.2.2.1
    hp.2.2.2.2.2.2.2 hq.2.2.2.2.2.2.2 (Or.inl (by omega))
  refine ⟨r,?_,hr,hdiff⟩
  exact lt_of_not_ge (fun h => hdiff (congrArg (Polynomial.eval (2:ℤ)) (e _ h)))

end Persist.Horizon.Book.Amplify
