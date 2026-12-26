# When Irrecoverability holds necessarily

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

Assume [[irrecoverability]] and [[possibly-witnessed-possibility-r]].
Use $L(p)$ from the [[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|loss test]].
It says that $p$ is true but cannot hold with the recovery property.
Irrecoverability is $\forall p\,\neg L(p)$.

First, Possibly Witnessed Possibility gives
[[possibly-witnessed-possibility-r-implies-witnessed-possibility-r|Witnessed Possibility]].
Together with Irrecoverability this gives
$$
 \Theta=\forall p\,\Box\neg L(p)
$$
by the [[witnessing-excludes-the-second-hat-gap|one-name argument]].
Thus no original proposition can witness a later failure.

Now apply the [[witnessing-the-nd-truth-condition|transfer for a pure formula]]
with $F(p)=\neg L(p)$. We obtain $\Box\forall p\,\neg L(p)$, which is
necessary Irrecoverability. Only this last step uses the stronger witnessing schema.
