import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory

namespace MeasureTheory.Measure

/-- The old API included an explicit measurability proof for the map. -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_ : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := inferInstance

end MeasureTheory.Measure
