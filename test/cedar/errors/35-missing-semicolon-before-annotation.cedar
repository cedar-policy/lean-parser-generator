permit(principal, action, resource)
when { principal.active }
@id("second")
forbid(principal, action, resource);
