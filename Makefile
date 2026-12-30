TEST_DIR=$(shell pwd)/test

.PHONY: test

test:
	eask prepare
	eask test ert $(TEST_DIR)/test-comment-index.el \
		$(TEST_DIR)/test-git-parsing.el \
		$(TEST_DIR)/test-git-analysis.el \
		$(TEST_DIR)/test-git-sandbox.el \
		$(TEST_DIR)/test-github-utils.el \
		$(TEST_DIR)/test-ediff-panes.el \
		$(TEST_DIR)/test-review-buffers.el

# Extracted Lean model.  The generated file is checked in, so `clean` does
# not remove it.
LEAN_DIR = Lean
LEAN_CORE = lgtm-core-lean.el
LEAN_SOURCES = $(shell find $(LEAN_DIR)/Lgtm -name '*.lean' -o -name '*.el') \
	$(wildcard $(LEAN_DIR)/*.lean) \
	$(LEAN_DIR)/lakefile.toml $(LEAN_DIR)/lake-manifest.json $(LEAN_DIR)/lean-toolchain

.PHONY: lean-core compile clean

compile: $(LEAN_CORE)
	eask prepare
	eask compile

lean-core: $(LEAN_CORE)

$(LEAN_CORE): $(LEAN_SOURCES)
	cd $(LEAN_DIR) && lake build Lgtm extract
	cd $(LEAN_DIR) && lake exe extract $(CURDIR)/$(LEAN_CORE)

clean:
	cd $(LEAN_DIR) && lake clean
	rm -f *.elc
