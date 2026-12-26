"""Compare the default map with the same map omitting the elementary return.

The mathematical input is writeups/elementary-returns.md. This checks the
consequences of its one simultaneous sign pattern, not the construction.
Run from logical-maps with python3 topics/classicism/checks/elementary_returns.py.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts"))
import pmap


def recount():
    data = pmap.load_topic("classicism")
    model_id = "principal-entrance-with-elementary-returns"
    with_model = pmap.Lynchpins(data)
    without = pmap.Lynchpins({
        **data,
        "models": [m for m in data["models"] if m["id"] != model_id],
    })
    assert model_id not in without.E.holds and model_id in with_model.E.holds
    assert not with_model.E.model_conflicts
    assert {"functional-choice-r", "modal-well-ordering-r",
            "necessary-weak-rigid-comprehension-r",
            "necessary-boolean-completeness-r"} <= with_model.E.holds[model_id]
    assert {"inextensible-comprehension-r", "atomicity-t", "rigid-power-r",
            "tame-rigidity-r", "weakly-rigid-power-r", "non-contingency-of-ch",
            "necessity-of-second-order-analysis"} <= with_model.E.fails[model_id]
    assert without.sets == with_model.sets and without.qmask == with_model.qmask
    before = without.progress()
    after = with_model.progress()
    print("Open in the map including the embedding hypothesis", after["open"])
    print("Open with the elementary return omitted", before["open"])
    rows = []
    for i, bit in without.openq:
        premises = without.sets[i][0]
        target = without.id_of[bit]
        if with_model.settled_status(premises, target) == "refuted":
            rows.append((" ".join(sorted(premises)), target))
    for i, (old, new) in enumerate(zip(without.qfalse, with_model.qfalse)):
        if old == "open" and new == "refuted":
            rows.append((" ".join(sorted(without.sets[i][0])), "False"))
    assert len(rows) == before["open"] - after["open"]
    print("Refutations using this model", len(rows))
    for premises, target in sorted(rows):
        print(premises, target, sep="\t")


if __name__ == "__main__":
    recount()
